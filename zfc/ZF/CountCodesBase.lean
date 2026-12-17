import ZF.RadiusBase
import ZF.OrbitRanks

/-! Finite incidence codes and equivariant vertex codes. -/
namespace ZF.Orbit
open Stage Tower
variable {M : Type} (s : Str M)

def HasCodes (G W B U X A : M) :=
  ∀ F, Tower.Fin s W F → Tower.Sub s F U → ∃ x, s.mem x X ∧
    ∀ g, s.mem g G → (Tower.act s A g x x ↔ Tower.Carries s W B g F F)

def EmbCode (G _W B U X A R : M) :=
  (∀ v, s.mem v U → ∃ x, s.mem x X ∧ Graph s R v x) ∧
  (∀ v w x y, s.mem v U → s.mem w U → s.mem x X → s.mem y X →
      Graph s R v x → Graph s R w y → (v = w ↔ x = y)) ∧
  (∀ g v w x y, s.mem g G → s.mem v U → s.mem w U → s.mem x X → s.mem y X →
      Graph s R v x → Graph s R w y → act s B g v w → act s A g x y)

def Enc (U X R E F z : M) :=
  ∀ a, s.mem a z ↔ s.mem a X ∧
    ∃ w x, s.mem w U ∧ s.mem x F ∧ Graph s R w a ∧ Ray.Edge s E w x

def Spot (W E U V : M) :=
  ∀ F x, Tower.Fin s W F → s.mem x V → ¬ s.mem x F → ∃ w, s.mem w U ∧
    Ray.Edge s E w x ∧ ∀ y, s.mem y F → ¬ Ray.Edge s E w y

variable {s} {W E G B X A Y C U V R F Z g x y z a b : M}

theorem base_code (h : Models s) {B G : M} (_iv : Invariant s G W B U) :
    ∃ R, EmbCode s G W B U U B R := by
  obtain ⟨D,hd⟩ := TreeRec.pairBox h U U
  obtain ⟨L,hl⟩ : ∃ L, ∀ t, s.mem t L ↔ s.mem t D ∧
    ∃ v, t = s.pair v v := by separate_fo h
  have same (x y) (xy : Graph s L x y) : x = y := by
    obtain ⟨_,v,e⟩ := (hl _).mp xy
    obtain ⟨hx,hy⟩ := h.pair_inj.mp e
    exact hx.trans hy.symm
  refine ⟨L,fun v hv => ⟨v,hv,(hl _).mpr ⟨hd _ _ hv hv,v,rfl⟩⟩,?_,?_⟩
  · intro v w x y _ _ _ _ vx wy
    rw [same v x vx,same w y wy]
  · intro g v w x y _ _ _ _ _ vx wy ag
    rw [← same v x vx,← same w y wy]; exact ag

theorem enc_exists (h : Models s) (U X R E F : M) : ∃ z, Enc s U X R E F z := by
  unfold Enc
  separate_fo h

theorem enc_char (ec : EmbCode s G W B U X A R) (sp : Spot s W E U V)
    (ff : Tower.Fin s W F) (en : Enc s U X R E F z) (hx : s.mem x V) :
    s.mem x F ↔ ∀ w a, s.mem w U → s.mem a X → Graph s R w a →
      Ray.Edge s E w x → s.mem a z := by
  constructor
  · exact fun h' w a hw ha gw e => (en a).mpr ⟨ha,w,x,hw,h',gw,e⟩
  · intro ew
    by_contra no
    obtain ⟨w,hw,hx',ne⟩ := sp F x ff hx no
    obtain ⟨a,ha,wa⟩ := ec.1 _ hw
    obtain ⟨_,u,y,hu,hy,ua,e⟩ := (en a).mp (ew _ _ hw ha wa hx')
    obtain rfl := (ec.2.1 _ _ _ _ hw hu ha ha wa ua).mpr rfl
    exact ne y hy e

/-- A ball is a union of entire colours. This form of invariance allows
transport in both directions without additional restrictions on g. -/
def Stable (s : Str M) (G W B U : M) :=
  ∀ g, s.mem g G → Carries s W B g U U

theorem stable_of_inv (h : Models s) (ag : Ray.Automorphisms s W E G B)
    (inv : Invariant s G W B U) : Stable s G W B U := by
  intro g hg x y hx hy xy
  obtain ⟨j,hj,e⟩ := (ag.permutations h).2.1 _ hg
  exact ⟨fun a => inv.2 _ _ _ hg a hy xy,fun a => inv.2 _ _ _ hj a hx ((e _ _ hx hy).mp xy)⟩

theorem enc_carries (h : Models s) (ag : Ray.Automorphisms s W E G B) (hg : s.mem g G)
    (iv : Invariant s G W B U) (px : Perm s X A g) (ec : EmbCode s G W B U X A R)
    (ff : Tower.Fin s W F) (fz : Tower.Fin s W Z)
    (en : Enc s U X R E F a) (em : Enc s U X R E Z b)
    (cg : Carries s W B g F Z) :
    Carries s X A g a b := by
  have pg := (ag.permutations h).1 g hg
  have auto := (ag.1 _).mp hg
  intro u v hu hv uv
  constructor
  · intro ua
    obtain ⟨_,w,x,hw,hx,wu,e⟩ := (en _).mp ua
    obtain ⟨y,hy,xy⟩ := pg.1 x (ff.1 _ hx)
    obtain ⟨t,ht,wt⟩ := pg.1 w (iv.1 _ hw)
    have tu := iv.2 _ _ _ hg hw ht wt
    obtain ⟨l,hl,tl⟩ := ec.1 t tu
    have ul := ec.2.2 _ _ _ _ _ hg hw tu hu hl wu tl wt
    obtain rfl := px.2.2.1 _ _ _ hu hv hl uv ul
    exact (em _).mpr ⟨hv,t,y,tu,(cg _ _ (ff.1 _ hx) hy xy).mp hx,tl,
      (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp wt).2 ((ag.2 _ _ _).mp xy).2).2.mp e⟩
  · intro vb
    obtain ⟨_,t,y,ht,hy,tv,e⟩ := (em _).mp vb
    obtain ⟨x,hx,xy⟩ := pg.2.1 _ (fz.1 _ hy)
    obtain ⟨w,hw,wt⟩ := pg.2.1 _ (iv.1 _ ht)
    have wu := (stable_of_inv h ag iv g hg _ _ hw (iv.1 _ ht) wt).mpr ht
    obtain ⟨l,hl,wl⟩ := ec.1 w wu
    have lv := ec.2.2 _ _ _ _ _ hg wu ht hl hv wl tv wt
    obtain rfl := px.2.2.2 _ _ _ hu hl hv uv lv
    exact (en _).mpr ⟨hu,w,x,wu,(cg _ _ hx (fz.1 _ hy) xy).mpr hy,wl,
      (auto.2.2.2 _ _ _ _ ((ag.2 _ _ _).mp wt).2 ((ag.2 _ _ _).mp xy).2).2.mpr e⟩

end ZF.Orbit
