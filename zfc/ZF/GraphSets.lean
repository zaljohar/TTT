import ZF.TheoryNat
import ZF.AutoSep
import ZF.RecursionBase

/-!
# The graph of Section 2, the sets of colours, addresses and vertices

The disjoint sum used for the address recursion is realized by preserving
each old address and tagging each new triple by its time. Thus the tag is
the vertex itself. The proof below verifies the disjointness and gives the
identity map as the address injection on earlier slices. All indices are
the natural numbers of the ambient first-order structure.
-/
namespace ZF.Ray
open Stage

variable {M : Type} (s : Str M)

def Omega (N : M) := ∀ i, s.mem i N ↔ Num s i
def Sub (x y : M) := ∀ z, s.mem z x → s.mem z y
def PowerStep (_ x y : M) := ∀ u, s.mem u y ↔ Sub s u x
def Base (i k : M) := s.pair s.zero (s.pair i k)
def Extra (i z : M) := s.pair (s.pair s.zero s.zero) (s.pair i z)
def Large (i : M) := ∃ j k, s.mem j k ∧ s.mem k i
def Colour (N B c : M) :=
  (∃ i k, s.mem i N ∧ s.mem k N ∧ c = Base s i k) ∨
  (∃ i A z, s.mem i N ∧ Large s i ∧ Graph s B i A ∧ s.mem z A ∧ c = Extra s i z)
def Palette (N B C : M) := ∀ c, s.mem c C ↔ Colour s N B c

def Point (i c b A : M) := s.pair i (s.pair c (s.pair b A))
def Slice (C i D x : M) :=
  ∃ c b A, s.mem c C ∧ s.mem b D ∧ Sub s A D ∧ x = Point s i c b A
def AddressStep (C i D E : M) := ∀ x, s.mem x E ↔ s.mem x D ∨ Slice s C i D x
def AtTime (C F i x : M) := ∃ D, Graph s F i D ∧ Slice s C i D x
def Vertices (N C F W : M) :=
  ∀ x, s.mem x W ↔ ∃ i, s.mem i N ∧ AtTime s C F i x
def SliceGraph (N C F S : M) :=
  ∀ z, s.mem z S ↔ ∃ i, s.mem i N ∧ ∃ X, z = s.pair i X ∧
    ∀ x, s.mem x X ↔ AtTime s C F i x

def AddressSpec (N C F : M) :=
  ∀ i D, s.mem i N → Graph s F i D → ∀ x,
    s.mem x D ↔ s.mem x N ∨ ∃ j, s.mem j i ∧ AtTime s C F j x

variable {s} {N B C F S W : M}

theorem single (h : Models s) (x : M) : ∃ X, s.mem x X := by
  obtain ⟨X,he⟩ := h.pairing x x
  exact ⟨X,(he x).mpr (.inl rfl)⟩

theorem rangeBox (h : Models s) (f : M) : ∃ Y, ∀ i y, Graph s f i y → s.mem y Y := by
  obtain ⟨U,hU⟩ := h.union f
  obtain ⟨V,hV⟩ := h.union U
  refine ⟨V,fun i y hy => ?_⟩
  obtain ⟨p,hp⟩ := h.pairing i y
  have hmem := (h.kap i y p).mpr (.inr hp)
  exact (hV y).mpr ⟨p,(hU p).mpr ⟨s.pair i y,hy,hmem⟩,(hp y).mpr (.inr rfl)⟩

def powerQ : Relation 3 (fun {_} r v => PowerStep r (v 0) (v 1) (v 2)) := by reify_fo

theorem tower (h : Models s) (N : M) : ∃ B, Iterates s N (PowerStep s) B := by
  have ht (i : M) (_ : Num s i) (x : M) : ∃! y, PowerStep s i x y := by
    obtain ⟨Y,hY⟩ := h.power x
    exact ⟨Y,hY,fun Z hZ => h.ext fun z => (hZ z).trans (hY z).symm⟩
  exact iterate h N powerQ (fun _ => s.zero) ht

theorem palette (h : Models s) (N B : M) : ∃ C, Palette s N B C := by
  obtain ⟨V,hV⟩ := rangeBox h B
  obtain ⟨U,hU⟩ := h.union V
  obtain ⟨X,hX⟩ := h.binUnion N U
  obtain ⟨P,hP⟩ := TreeRec.pairBox h N X
  obtain ⟨T,hT⟩ := h.pairing s.zero (s.pair s.zero s.zero)
  obtain ⟨Y,hY⟩ := TreeRec.pairBox h T P
  obtain ⟨C,hC⟩ : ∃ C, ∀ c, s.mem c C ↔ s.mem c Y ∧ Colour s N B c := by separate_fo h
  refine ⟨C,fun c => (hC c).trans ⟨And.right,fun hc => ⟨?_,hc⟩⟩⟩
  rcases hc with ⟨i,k,hi,hk,rfl⟩|⟨i,A,z,hi,_,he,hz,rfl⟩
  · exact hY _ _ ((hT _).mpr (.inl rfl)) (hP i k hi ((hX k).mpr (.inl hk)))
  · have hz' := (hU z).mpr ⟨A,hV _ _ he,hz⟩
    exact hY _ _ ((hT _).mpr (.inr rfl)) (hP i z hi ((hX z).mpr (.inr hz')))

theorem slice (h : Models s) (C i D : M) :
    ∃ X, ∀ x, s.mem x X ↔ Slice s C i D x := by
  obtain ⟨P,hP⟩ := h.power D
  obtain ⟨B,hB⟩ := TreeRec.pairBox h D P
  obtain ⟨J,hJ⟩ := TreeRec.pairBox h C B
  obtain ⟨L,hL⟩ := single h i
  obtain ⟨K,hK⟩ := TreeRec.pairBox h L J
  obtain ⟨X,hX⟩ : ∃ X, ∀ x, s.mem x X ↔ s.mem x K ∧ Slice s C i D x := by separate_fo h
  refine ⟨X,fun x => (hX x).trans ⟨And.right,fun hx => ⟨?_,hx⟩⟩⟩
  obtain ⟨c,b,A,hc,hb,ha,rfl⟩ := hx
  exact hK _ _ hL (hJ _ _ hc (hB _ _ hb ((hP A).mpr ha)))

def addrQ : Relation 4 (fun {_} r v => AddressStep r (v 3) (v 0) (v 1) (v 2)) := by reify_fo

theorem addresses (h : Models s) (N C : M) : ∃ F, Iterates s N (AddressStep s C) F := by
  have ht (i : M) (_ : Num s i) (D : M) : ∃! E, AddressStep s C i D E := by
    obtain ⟨X,hX⟩ := slice h C i D
    obtain ⟨E,hE⟩ := h.binUnion D X
    have he : AddressStep s C i D E := fun x => (hE x).trans (or_congr Iff.rfl (hX x))
    exact ⟨E,he,fun Z hZ => h.ext fun z => (hZ z).trans (he z).symm⟩
  exact iterate h N addrQ (fun _ => C) ht

theorem getAddr (it : Iterates s N (AddressStep s C) F) {i : M} (ni : Num s i) :
    ∃ D, Graph s F i D := by
  obtain ⟨D,hD⟩ := it.2.1 i ni
  exact ⟨D,(hD D).mpr rfl⟩

theorem uniqueAddr (it : Iterates s N (AddressStep s C) F) {i D E : M} (ni : Num s i)
    (hd : Graph s F i D) (he : Graph s F i E) : D = E := by
  obtain ⟨X,hX⟩ := it.2.1 i ni
  exact ((hX _).mp hd).trans ((hX _).mp he).symm

theorem sliceGraph (h : Models s) (hn : Omega s N)
    (it : Iterates s N (AddressStep s C) F) : ∃ S, SliceGraph s N C F S := by
  unfold SliceGraph
  replace_fo h
  intro i hi
  have ni := (hn i).mp hi
  obtain ⟨D,hD⟩ := getAddr it ni
  obtain ⟨X,hX⟩ := slice h C i D
  have ex (x : M) : s.mem x X ↔ AtTime s C F i x := by
    rw [hX]
    refine ⟨fun hx => ⟨D,hD,hx⟩,?_⟩
    rintro ⟨E,hE,hx⟩
    exact uniqueAddr it ni hE hD ▸ hx
  refine ⟨s.pair i X,⟨X,rfl,ex⟩,?_⟩
  rintro z ⟨Y,rfl,hY⟩
  exact congrArg (s.pair i) (h.ext fun x => (hY x).trans (ex x).symm)

theorem vertices (h : Models s) (hn : Omega s N)
    (it : Iterates s N (AddressStep s C) F) (hs : SliceGraph s N C F S) :
    ∃ W, Vertices s N C F W := by
  obtain ⟨V,hV⟩ := rangeBox h S
  obtain ⟨U,hU⟩ := h.union V
  obtain ⟨W,hW⟩ : ∃ W, ∀ x, s.mem x W ↔ s.mem x U ∧
      ∃ i, s.mem i N ∧ AtTime s C F i x := by separate_fo h
  refine ⟨W,fun x => (hW x).trans ⟨And.right,fun hx => ⟨?_,hx⟩⟩⟩
  obtain ⟨i,hi,hx⟩ := hx
  obtain ⟨D,hD⟩ := getAddr it ((hn i).mp hi)
  obtain ⟨X,hX⟩ := slice h C i D
  -- A slice is recovered from the graph by taking its fibres.
  have ex : ∃ Y, ∀ y, s.mem y Y ↔ AtTime s C F i y := by
    exact ⟨X,fun y => (hX y).trans ⟨fun e => ⟨D,hD,e⟩,fun ⟨Z,hZ,hy⟩ =>
      uniqueAddr it ((hn i).mp hi) hZ hD ▸ hy⟩⟩
  obtain ⟨Y,hY⟩ := ex
  have hy : Graph s S i Y := (hs _).mpr ⟨i,hi,Y,rfl,hY⟩
  exact (hU x).mpr ⟨Y,hV _ _ hy,(hY _).mpr hx⟩

end ZF.Ray
