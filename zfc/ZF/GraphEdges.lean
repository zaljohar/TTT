import ZF.GraphSets
import ZF.TheoryPure

/-! The graph relation, address verification, and incidence laws. -/
namespace ZF.Ray
open Stage
variable {M : Type} (s : Str M)

def At (c i k : M) := c = Base s i k ∨ (k = s.zero ∧ ∃ z, c = Extra s i z)
def Allow (c d : M) := ∃ i k l, At s c i k ∧ At s d i l ∧ (Succ s k l ∨ Succ s l k)
def Later (x y : M) := ∃ i c b A j d u B,
  x = Point s i c b A ∧ y = Point s j d u B ∧ s.mem j i ∧ Allow s c d ∧ s.mem y A
def Edges (W E : M) := ∀ t, s.mem t E ↔
  ∃ x y, s.mem x W ∧ s.mem y W ∧ (Later s x y ∨ Later s y x) ∧ t = s.pair x y

def Edge (E x y : M) := s.mem (s.pair x y) E

def Built (N B C F S W E : M) :=
  Omega s N ∧ Iterates s N (PowerStep s) B ∧ Palette s N B C ∧
  Iterates s N (AddressStep s C) F ∧ SliceGraph s N C F S ∧
  Vertices s N C F W ∧ Edges s W E ∧ AddressSpec s N C F

variable {s} {N B C F S W E : M}

theorem edges (h : Models s) (W : M) : ∃ E, Edges s W E := by
  obtain ⟨K,hK⟩ := TreeRec.pairBox h W W
  obtain ⟨E,hE⟩ : ∃ E, ∀ t, s.mem t E ↔ s.mem t K ∧
      ∃ x y, s.mem x W ∧ s.mem y W ∧ (Later s x y ∨ Later s y x) ∧
        t = s.pair x y := by separate_fo h
  refine ⟨E,fun t => (hE t).trans ⟨And.right,fun ht => ⟨?_,ht⟩⟩⟩
  obtain ⟨x,y,hx,hy,_,rfl⟩ := ht
  exact hK x y hx hy

theorem point_inj (h : Models s) {i c b A j d u V : M} :
    Point s i c b A = Point s j d u V ↔ i=j ∧ c=d ∧ b=u ∧ A=V := by
  simp only [Point,h.pair_inj]

theorem point_time (h : Models s) {i c b A j x : M} (hx : x = Point s i c b A)
    (ht : AtTime s C F j x) : i = j := by
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := ht
  exact ((point_inj h).mp (hx.symm.trans he)).1

theorem edges_iff (h : Models s) (he : Edges s W E) (x y : M) :
    Edge s E x y ↔ s.mem x W ∧ s.mem y W ∧ (Later s x y ∨ Later s y x) := by
  refine (he _).trans ⟨?_,fun ⟨hx,hy,hl⟩ => ⟨x,y,hx,hy,hl,rfl⟩⟩
  rintro ⟨u,v,hu,hv,hl,eq⟩
  obtain ⟨rfl,rfl⟩ := h.pair_inj.mp eq
  exact ⟨hu,hv,hl⟩

theorem edge_symm (h : Models s) (he : Edges s W E) {x y : M} (hw : Edge s E x y) :
    Edge s E y x := by
  obtain ⟨hx,hy,hxy⟩ := (edges_iff h he x y).mp hw
  exact (edges_iff h he y x).mpr ⟨hy,hx,hxy.symm⟩

theorem later_iff (h : Models s) {i c b A j d u V : M} :
    Later s (Point s i c b A) (Point s j d u V) ↔
      s.mem j i ∧ Allow s c d ∧ s.mem (Point s j d u V) A := by
  refine ⟨?_,fun he => ⟨i,c,b,A,j,d,u,V,rfl,rfl,he⟩⟩
  rintro ⟨i',c',b',A',j',d',u',V',hx,hy,he⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (point_inj h).mp hx
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (point_inj h).mp hy
  exact he

theorem edge_same (h : Models s) (he : Edges s W E) {i c b A d u V : M} :
    ¬ Edge s E (Point s i c b A) (Point s i d u V) := by
  intro hh
  rcases ((edges_iff h he _ _).mp hh).2.2 with hh|hh <;>
    exact h.mem_irrefl i ((later_iff h).mp hh).1

theorem edge_earlier (h : Models s) (he : Edges s W E) {i c b A j d u V : M}
    (hx : s.mem (Point s i c b A) W) (hy : s.mem (Point s j d u V) W)
    (ni : Num s i) (hj : s.mem j i) :
    Edge s E (Point s i c b A) (Point s j d u V) ↔
      Allow s c d ∧ s.mem (Point s j d u V) A := by
  rw [edges_iff h he,later_iff h,later_iff h]
  have hh : ¬ s.mem i j := fun hu => h.mem_irrefl i ((numGood h ni).1 j i hj hu)
  simp [hh,hx,hy,hj]

end ZF.Ray
