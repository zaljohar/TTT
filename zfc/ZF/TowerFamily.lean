import ZF.TowerFinite

/-!
One support family and one set of towers for all invariant bases in W.
The quantification over invariant bases therefore need not be countable.
-/
namespace ZF.Tower
open Code.Support Stage
variable {M : Type} {s : Str M} {G W A S F D X P g : M}

theorem restrict (inv : Invariant s G W A X) (a : Action s G S W A) :
    Action s G S X A := by
  have wx := inv.1
  refine ⟨?_,?_,?_⟩
  · intro g hg
    have pg := a.1 _ hg
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,xy⟩ := pg.1 _ (wx _ hx)
      exact ⟨y,inv.2 _ _ _ hg hx hy xy,xy⟩
    · intro y hy
      obtain ⟨x,hx,xy⟩ := pg.2.1 _ (wx _ hy)
      obtain ⟨k,hk,kg⟩ := a.2.1 g hg
      exact ⟨x,inv.2 _ _ _ hk hy hx ((kg _ _ hx (wx _ hy)).mp xy),xy⟩
    · exact fun x y z hx hy hz => pg.2.2.1 _ _ _ (wx _ hx) (wx _ hy) (wx _ hz)
    · exact fun x y z hx hy hz => pg.2.2.2 _ _ _ (wx _ hx) (wx _ hy) (wx _ hz)
  · intro g hg
    obtain ⟨k,hk,kg⟩ := a.2.1 _ hg
    exact ⟨k,hk,fun x y hx hy => kg _ _ (wx _ hx) (wx _ hy)⟩
  · intro g D hg hd
    obtain ⟨R,hr,ref⟩ := a.2.2 _ _ hg hd
    refine ⟨R,hr,?_⟩
    intro j hj rj
    obtain ⟨k,hk,dk,ck⟩ := ref _ hj rj
    exact ⟨k,hk,dk,fun x y z w hx hy hz hw => ck _ _ _ _ (wx _ hx) (wx _ hy)
      (wx _ hz) (wx _ hw)⟩

theorem unique (h : Models s) {f j : M}
    (sf : Sequence s G S X A f) (sj : Sequence s G S X A j) : f = j := by
  obtain ⟨N,hN⟩ := numbers h
  obtain ⟨U,hu⟩ : ∃ U, ∀ n, s.mem n U ↔ s.mem n N ∧
      ∀ y, Graph s f n y ↔ Graph s j n y := by separate_fo h
  have ind : Ind s U := by
    refine ⟨(hu _).mpr ⟨(hN _).mpr (numZero s),fun y =>
      (sf.1.2.2.1 _).trans (sj.1.2.2.1 _).symm⟩,?_⟩
    intro n hn
    obtain ⟨nn,eq⟩ := (hu n).mp hn
    have ni := (hN _).mp nn
    obtain ⟨m,hm⟩ := h.adjoin n n
    obtain ⟨p,hp⟩ := sf.1.2.1 n ni
    have fp := (hp p).mpr rfl
    have jp := (eq p).mp fp
    exact ⟨m,(hu _).mpr ⟨(hN _).mpr (succNum h ni hm),
      fun y => (sf.1.2.2.2 _ _ _ _ ni hm fp).trans
        (sj.1.2.2.2 _ _ _ _ ni hm jp).symm⟩,hm⟩
  apply h.ext
  intro t
  constructor
  · intro ht
    obtain ⟨n,y,ni,rfl⟩ := sf.1.1 t ht
    exact (((hu _).mp (ni U ind)).2 y).mp ht
  · intro ht
    obtain ⟨n,y,ni,rfl⟩ := sj.1.1 t ht
    exact (((hu _).mp (ni U ind)).2 y).mpr ht

def Family (s : Str M) (G W A S K : M) :=
  Supports s G W A S ∧ Basis s G S ∧
  (∀ t, s.mem t K ↔ ∃ X f, Invariant s G W A X ∧ t = s.pair X f ∧ Sequence s G S X A f) ∧
  (∀ X, Invariant s G W A X → Fixed s G S X A ∧
    ∃ f, (∀ j, Graph s K X j ↔ j = f) ∧ Sequence s G S X A f)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem family (h : Models s) (ac : Permutations s G W A) : ∃ S K, Family s G W A S K := by
  obtain ⟨S,hs⟩ := supports h G W A
  have a := action h hs ac
  have fx := fixed h hs
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨U,hu⟩ : ∃ U, ∀ X, s.mem X U ↔ s.mem X P ∧ Invariant s G W A X := by separate_fo h
  have eq (X) : s.mem X U ↔ Invariant s G W A X :=
    (hu _).trans ⟨And.right,fun i => ⟨(hp _).mpr i.1,i⟩⟩
  have ex : ∃ K, ∀ t, s.mem t K ↔ ∃ X, s.mem X U ∧
      ∃ f, t = s.pair X f ∧ Sequence s G S X A f := by
    replace_fo h
    intro X hx
    obtain ⟨f,sf⟩ := build h G S X A (restrict ((eq _).mp hx) a)
    refine ⟨s.pair X f,⟨f,rfl,sf⟩,?_⟩
    rintro t ⟨j,rfl,sj⟩
    exact congrArg (s.pair X) (unique h sj sf)
  obtain ⟨K,hk⟩ := ex
  refine ⟨S,K,hs,basis h hs,?_,?_⟩
  · intro t
    rw [hk]
    exact ⟨fun ⟨X,hx,f,e,sf⟩ => ⟨X,f,(eq _).mp hx,e,sf⟩,
      fun ⟨X,f,iv,e,sf⟩ => ⟨X,(eq _).mpr iv,f,e,sf⟩⟩
  · intro X ix
    obtain ⟨f,sf⟩ := build h G S X A (restrict ix a)
    refine ⟨fun x hx => fx x (ix.1 x hx),f,?_,sf⟩
    intro j
    rw [Graph,hk]
    constructor
    · rintro ⟨Y,_,q,e,sq⟩
      obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
      exact unique h sq sf
    · rintro rfl
      exact ⟨X,(eq _).mpr ix,j,rfl,sf⟩

def familySpec (s : Str M) := ∀ G W A, Permutations s G W A → ∃ S K, Family s G W A S K
def familySentence : Sentence familySpec := by reify_fo
theorem familyClosed : familySentence.form.Closed := by check_fo_closed
theorem pure_family : Proves PureZFC (purify familySentence.form) := by
  apply (pure_iff _).mpr
  apply complete
  intro M _ s h v
  exact (familySentence.correct _ _).mpr (fun _ _ _ => family h)

end ZF.Tower
