import ZF.SliceBase
import ZF.BackForthBase

/-! Changes of direction and sets of eligible vertices in the internal graph. -/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)
def Reverse (f g : M) :=
  (∀ z, s.mem z g → ∃ x y, z = s.pair y x ∧ Graph s f x y) ∧
    ∀ x y, Graph s g y x ↔ Graph s f x y

def Right (C R y : M) := ∃ a b, Col s y b ∧ s.mem a C ∧ Graph s R a b

def Mutual (C W E R f g : M) :=
  Sub s f g ∧
  (∀ z, s.mem z g → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W ∧ Relates s R x y) ∧
  (∀ x y u v, Graph s g x y → Graph s g u v →
    (x = u ↔ y = v) ∧ (Edge s E x u ↔ Edge s E y v)) ∧
  (∀ x, s.mem x W → Eligible s C R x → ∃ y, Graph s g x y) ∧
  (∀ y, s.mem y W → Right s C R y → ∃ x, Graph s g x y)

variable {s} {N B C F S W E R R' f g : M}
theorem reverse_data (h : Models s) (f : M) : ∃ g, Reverse s f g := by
  obtain ⟨U,hU⟩ := h.union f
  obtain ⟨A,hA⟩ := h.union U
  obtain ⟨Box,hBox⟩ := TreeRec.pairBox h A A
  obtain ⟨g,hg⟩ : ∃ g, ∀ z, s.mem z g ↔ s.mem z Box ∧
    ∃ x y, z = s.pair y x ∧ Graph s f x y := by separate_fo h
  refine ⟨g,fun z hz => ((hg z).mp hz).2, fun x y => (hg _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,i,j,e,hij⟩
    obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
    exact hij
  · intro hxy
    obtain ⟨p,hp⟩ := h.pairing x y
    have hu := (hU p).mpr ⟨_,hxy,(h.kap x y _).mpr (.inr hp)⟩
    have hx := (hA _).mpr ⟨p,hu,(hp _).mpr (.inl rfl)⟩
    have hy := (hA _).mpr ⟨p,hu,(hp _).mpr (.inr rfl)⟩
    exact ⟨hBox _ _ hy hx,x,y,rfl,hxy⟩

theorem Reverse.compat (r : Reverse s R R') (hr : Compatible s R) : Compatible s R' :=
  fun a b c d x y => (hr _ _ _ _ ((r.2 b a).mp x) ((r.2 d c).mp y)).symm

theorem Reverse.go_back (r : Reverse s R R') (y : M) :
    Eligible s C R' y ↔ Right s C R y := by
  constructor
  · rintro ⟨b,a,hb,ha,ab⟩
    exact ⟨a,b,hb,ha,(r.2 a b).mp ab⟩
  · rintro ⟨a,b,hb,ha,ab⟩
    exact ⟨b,a,hb,ha,(r.2 a b).mpr ab⟩

theorem reverse_iso (h : Models s) (r : ∀ a b, Graph s R' b a ↔ Graph s R a b)
    (hf : BoundedIso s C F W E R f) (fg : Reverse s f g) :
    BoundedIso s C F W E R' g := by
  obtain ⟨n,hn,bound⟩ := hf.2.2
  refine ⟨?_,?_,n,hn,?_⟩
  · intro z hz
    obtain ⟨x,y,rfl,e⟩ := fg.1 z hz
    obtain ⟨hx,hy,a,b,ha,hb,ab⟩ := hf.entry h e
    exact ⟨y,x,rfl,hy,hx,b,a,hb,ha,(r a b).mpr ab⟩
  · intro x y u v p q
    obtain ⟨e,i⟩ := hf.2.1 _ _ _ _ ((fg.2 y x).mp p) ((fg.2 v u).mp q)
    exact ⟨e.symm,i.symm⟩
  · exact fun x y he => (bound y x ((fg.2 _ _).mp he)).symm

theorem col_ground (h : Models s) (hw : Vertices s N C F W)
    {x a : M} (hx : s.mem x W) (ha : Col s x a) : s.mem a C := by
  obtain ⟨i,_,_,_,b,t,A,hb,_,_,he⟩ := (hw x).mp hx
  exact (ha.unique h ⟨i,t,A,he⟩).symm ▸ hb

theorem isoFamily (h : Models s) (C F W E R : M) :
    ∃ D, ∀ f, s.mem f D ↔ BoundedIso s C F W E R f := by
  obtain ⟨Box,hBox⟩ := TreeRec.pairBox h W W
  obtain ⟨P,hP⟩ := h.power Box
  obtain ⟨D,hD⟩ : ∃ D, ∀ f, s.mem f D ↔ s.mem f P ∧ BoundedIso s C F W E R f := by
    separate_fo h
  refine ⟨D,fun f => (hD _).trans ⟨And.right,fun hf => ⟨(hP f).mpr ?_,hf⟩⟩⟩
  intro z hz
  obtain ⟨x,y,rfl,hx,hy,_⟩ := hf.1 _ hz
  exact hBox x y hx hy

theorem time_data (h : Models s) (N W C F : M) :
    ∃ T, ∀ i x, s.mem i N → s.mem x W → (Graph s T i x ↔ AtTime s C F i x) := by
  obtain ⟨Box,hBox⟩ := TreeRec.pairBox h N W
  obtain ⟨T,hT⟩ : ∃ T, ∀ t, s.mem t T ↔ s.mem t Box ∧
    ∃ i x, t = s.pair i x ∧ AtTime s C F i x := by separate_fo h
  refine ⟨T,fun i x hi hx => (hT _).trans ⟨?_,fun e => ⟨hBox i x hi hx,i,x,rfl,e⟩⟩⟩
  rintro ⟨_,j,y,e,hy⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp e
  exact hy
end ZF.Ray
