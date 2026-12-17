import ZF.GraphEdges
/-! The conditions for bounded partial graph isomorphisms in Section 2.2. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def Compatible (R : M) := ∀ a b c d, Graph s R a b → Graph s R c d →
  (Allow s a c ↔ Allow s b d)

def Col (x a : M) := ∃ i b A, x = Point s i a b A

def Eligible (C R x : M) := ∃ a b, Col s x a ∧ s.mem b C ∧ Graph s R a b

def Relates (R x y : M) := ∃ a b, Col s x a ∧ Col s y b ∧ Graph s R a b

def BoundedIso (C F W E R f : M) :=
  (∀ z, s.mem z f → ∃ x y, z = s.pair x y ∧ s.mem x W ∧ s.mem y W ∧ Relates s R x y) ∧
  (∀ x y u v, Graph s f x y → Graph s f u v → (x=u ↔ y=v) ∧ (Edge s E x u ↔ Edge s E y v)) ∧
  (∃ n, Num s n ∧ ∀ x y, Graph s f x y →
    (∃ i, s.mem i n ∧ AtTime s C F i x) ∧ ∃ j, s.mem j n ∧ AtTime s C F j y)

variable {s} {C F W E R f x y a b : M}

theorem BoundedIso.entry (iso : BoundedIso s C F W E R f) (h : Models s) (e : Graph s f x y) :
    s.mem x W ∧ s.mem y W ∧ Relates s R x y := by
  obtain ⟨u,v,w,hs⟩ := iso.1 _ e
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp w
  exact hs

theorem Col.unique (hx : Col s x a) (h : Models s) (hy : Col s x b) : a = b := by
  obtain ⟨i,b,A,e⟩ := hx
  obtain ⟨j,c,B,f⟩ := hy
  exact ((point_inj h).mp (e.symm.trans f)).2.1

theorem Col.in_palette (hx : Col s x a) (h : Models s) {N : M}
    (hw : Vertices s N C F W) (hm : s.mem x W) : s.mem a C := by
  obtain ⟨i,_,D,_,d,b,A,hd,_,_,e⟩ := (hw x).mp hm
  exact (hx.unique h ⟨i,b,A,e⟩).symm ▸ hd

end ZF.Ray
