import ZF.GraphBuild
import ZF.TheoryPure
import ZF.QuoteClosed

/-!
# Cumulative powerset blocks in the first-order structure

Each new block is the union of all finite powerset iterates of a
transitive starting set. No closure under arbitrary countable sequences
at a singular limit is assumed.
-/
namespace ZF.Beth
open Stage TreeRec
variable {M : Type} (s : Str M)

def Block (A B : M) := ∃ F, Iterates s A (Ray.PowerStep s) F ∧
  ∀ x, s.mem x B ↔ ∃ i X, Num s i ∧ Graph s F i X ∧ s.mem x X

def Four (N B C D L : M) := Ray.Omega s N ∧ Block s N B ∧
  Block s B C ∧ Block s C D ∧ Block s D L

/-- An explicit cardinal bound. A transitive envelope of x injects
into a single finite stage of the last block. -/
def Hereditary (D x : M) := ∃ F n Y A, Iterates s D (Ray.PowerStep s) F ∧ Num s n ∧
  Graph s F n Y ∧ Tr s A ∧ s.mem x A ∧ ∃ f,
    (∀ a, s.mem a A → ∃ b, s.mem b Y ∧ Graph s f a b) ∧
    ∀ a b u v, s.mem a A → s.mem b A → s.mem u Y → s.mem v Y →
      Graph s f a u → Graph s f b v → (a = b ↔ u = v)

structure Closed (B : M) : Prop where
  trans : ∀ {X x}, s.mem X B → s.mem x X → s.mem x B
  sub : ∀ {X Y}, s.mem X B → TreeRec.Sub s Y X → s.mem Y B
  power : ∀ {X}, s.mem X B → ∃ P, s.mem P B ∧ ∀ z, s.mem z P ↔ TreeRec.Sub s z X
  pair : ∀ {X Y}, s.mem X B → s.mem Y B → s.mem (s.pair X Y) B
  hull : ∀ {X Y}, s.mem X B → s.mem Y B → ∃ Z, s.mem Z B ∧ Tr s Z ∧ s.mem X Z ∧ s.mem Y Z

variable {s} {B X Y Z : M}

theorem Closed.box (cl : Closed s B) (h : Models s) (hx : s.mem X B) (hy : s.mem Y B) :
    ∃ P, s.mem P B ∧ ∀ x y, s.mem x X → s.mem y Y → s.mem (s.pair x y) P := by
  obtain ⟨W,hw,tr,xw,yw⟩ := cl.hull hx hy
  obtain ⟨P,ps,hp⟩ := cl.power hw
  obtain ⟨Q,qs,hq⟩ := cl.power ps
  refine ⟨Q,qs,fun x y h1 h2 => (hq _).mpr ?_⟩
  intro p hmem
  refine (hp _).mpr fun t ht => ?_
  rcases (h.kap x y _).mp hmem with e|e
  · rcases (e _).mp ht with rfl|rfl <;> exact tr _ _ xw h1
  · rcases (e _).mp ht with rfl|rfl
    · exact tr _ _ xw h1
    · exact tr _ _ yw h2

theorem Closed.rel (cl : Closed s B) (h : Models s) (hx : s.mem X B) (hy : s.mem Y B)
    (rel : ∀ z, s.mem z Z → ∃ x y, z = s.pair x y ∧ s.mem x X ∧ s.mem y Y) :
    s.mem Z B := by
  obtain ⟨P,ps,hp⟩ := cl.box h hx hy
  apply cl.sub ps
  intro z hz
  obtain ⟨x,y,rfl,h1,h2⟩ := rel z hz
  exact hp x y h1 h2

theorem Closed.fst (cl : Closed s B) (h : Models s) (xy : s.mem (s.pair X Y) B) : s.mem X B := by
  obtain ⟨p,hp⟩ := h.pairing X Y
  exact cl.trans (cl.trans xy ((h.kap _ _ _).mpr (.inr hp))) ((hp _).mpr (.inl rfl))

theorem Closed.snd (cl : Closed s B) (h : Models s) (xy : s.mem (s.pair X Y) B) : s.mem Y B := by
  obtain ⟨p,hp⟩ := h.pairing X Y
  exact cl.trans (cl.trans xy ((h.kap _ _ _).mpr (.inr hp))) ((hp _).mpr (.inr rfl))

theorem Closed.union (cl : Closed s B) (h : Models s) (hx : s.mem X B) :
    ∃ Z, s.mem Z B ∧ ∀ z, s.mem z Z ↔ ∃ u, s.mem u X ∧ s.mem z u := by
  obtain ⟨A,ha,tr,xa,_⟩ := cl.hull hx hx
  obtain ⟨Z,hz⟩ := h.union X
  refine ⟨Z,cl.sub ha ?_,hz⟩
  intro z e
  obtain ⟨u,ux,zu⟩ := (hz _).mp e
  exact tr _ _ (tr _ _ xa ux) zu

theorem block (h : Models s) (A : M) : ∃ B, Block s A B := by
  obtain ⟨F,it⟩ := Ray.tower h A
  obtain ⟨V,hv⟩ := Ray.rangeBox h F
  obtain ⟨U,hu⟩ := h.union V
  obtain ⟨B,hb⟩ : ∃ B, ∀ x, s.mem x B ↔ s.mem x U ∧
    ∃ i X, Num s i ∧ Graph s F i X ∧ s.mem x X := by separate_fo h
  refine ⟨B,F,it,fun x => (hb _).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  obtain ⟨i,X,_,ix,hx⟩ := e
  exact (hu x).mpr ⟨X,hv _ _ ix,hx⟩

end ZF.Beth
