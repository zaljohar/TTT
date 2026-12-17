import ZF.TowerFamily

/-! Each supported rank contains an injected copy of the base. -/
namespace ZF.Tower
open Stage
variable {M : Type} {s : Str M} {G S X A Y B V W f : M}

def Embeds (s : Str M) (W X : M) : Prop :=
  ∃ j, (∀ x, s.mem x W → ∃ y, s.mem y X ∧ Graph s j x y) ∧
    ∀ x y a b, s.mem x W → s.mem y W → s.mem a X → s.mem b X →
      Graph s j x a → Graph s j y b → (x = y ↔ a = b)

def Single (s : Str M) (x z : M) := ∀ u, s.mem u z ↔ u = x

theorem singleSupported (ac : Action s G S X A) (fx : Fixed s G S X A)
    (nx : Next s G S X A Y B) {x z : M} (hx : s.mem x X) (hz : Single s x z) :
    s.mem z Y := by
  obtain ⟨D,hd,stable⟩ := fx x hx
  apply (nx.1 _).mpr
  refine ⟨fun y hy => ((hz _).mp hy).symm ▸ hx,D,hd,?_⟩
  intro g hg gd a b ha hb ab
  rw [hz a,hz b]
  have xx := stable _ hg gd
  constructor
  · intro e
    subst a
    exact (ac.1 _ hg).2.2.1 _ _ _ hx hb hx ab xx
  · intro e
    subst b
    exact (ac.1 _ hg).2.2.2 _ _ _ ha hx hx ab xx

theorem liftEmbedding (h : Models s) (ac : Action s G S X A) (fx : Fixed s G S X A)
    (nx : Next s G S X A Y B) (em : Embeds s W X) : Embeds s W Y := by
  obtain ⟨j,hj,ij⟩ := em
  obtain ⟨P,hp⟩ := TreeRec.pairBox h W Y
  obtain ⟨k,hk⟩ : ∃ k, ∀ t, s.mem t k ↔ s.mem t P ∧
      ∃ w y x, t = s.pair w y ∧ s.mem w W ∧ s.mem x X ∧ Graph s j w x ∧ Single s x y := by
    separate_fo h
  have ent (w y) (kw : Graph s k w y) : ∃ x, s.mem x X ∧ Graph s j w x ∧ Single s x y := by
    obtain ⟨_,w',y',x,eq,_,hx⟩ := (hk _).mp kw
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
    exact ⟨x,hx⟩
  refine ⟨k,?_,?_⟩
  · intro w hw
    obtain ⟨x,hx,wx⟩ := hj _ hw
    obtain ⟨y,hy⟩ := h.pairing x x
    have ys : Single s x y := fun u => by simp [hy]
    have yY := singleSupported ac fx nx hx ys
    exact ⟨y,yY,(hk _).mpr ⟨hp _ _ hw yY,w,y,x,rfl,hw,hx,wx,ys⟩⟩
  · intro u v a b hu hv _ _ ua vb
    obtain ⟨x,hx,ux,ax⟩ := ent _ _ ua
    obtain ⟨y,hy,vy,by'⟩ := ent _ _ vb
    apply (ij _ _ _ _ hu hv hx hy ux vy).trans
    constructor
    · rintro rfl
      exact h.ext fun z => (ax z).trans (by' z).symm
    · rintro rfl
      exact (by' x).mp ((ax x).mpr rfl)

set_option maxHeartbeats 2500000 in
theorem lower (h : Models s) (it : Sequence s G S X A f) (fx : Fixed s G S X A)
    (em : Embeds s W X) :
    ∀ n, Num s n → ∀ U C, value s f n U C → Embeds s W U := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨I,hi⟩ : ∃ I, ∀ n, s.mem n I ↔ s.mem n N ∧
      ∀ U C, value s f n U C → Embeds s W U := by separate_fo h
  have ind : Ind s I := by
    refine ⟨(hi _).mpr ⟨(hN _).mpr (numZero s),?_⟩,?_⟩
    · intro U C v
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp ((it.1.2.2.1 _).mp v)
      exact em
    · intro n hn
      obtain ⟨nn,ih⟩ := (hi n).mp hn
      have ni := (hN _).mp nn
      obtain ⟨j,hj⟩ := h.adjoin n n
      refine ⟨j,(hi j).mpr ⟨(hN _).mpr (succNum h ni hj),?_⟩,hj⟩
      intro U C v
      obtain ⟨R,D,vr,ac,fr,_⟩ := it.2.1 n ni
      have nx := (it.2.2 _ _ _ _ _ _ ni hj vr v).1
      exact liftEmbedding h ac (fr (.inr fx)) nx (ih _ _ vr)
  exact fun n hn => ((hi _).mp (hn I ind)).2

end ZF.Tower
