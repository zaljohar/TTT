import ZF.TheoryClosure
import ZF.AutoSep

/-!
# Bounded recursion over the model's finite pair trees

The universe H is the least set containing 0 and closed under pairing in
the given model. Downward closure refers to pair projections. In particular
a recursive clause can inspect components below an additional constructor
tag. No external finiteness assumption on H is imposed.
-/
namespace ZF.TreeRec
variable {M : Type} (s : Str M)
open Function

def Down (D : M) : Prop :=
  ∀ a b, s.mem (s.pair a b) D → s.mem a D ∧ s.mem b D

def Good (H : M) : Prop :=
  s.mem s.zero H ∧
  (∀ x y, s.mem x H → s.mem y H → s.mem (s.pair x y) H) ∧
  Down s H ∧
  (∀ B, s.mem s.zero B → (∀ x y, s.mem x B → s.mem y B → s.mem (s.pair x y) B) →
     ∀ x, s.mem x H → s.mem x B)

def Eval (G x y : M) := s.mem (s.pair x y) G

def FunOn (G D X : M) := ∀ x, s.mem x D → ∃! y, s.mem y X ∧ Eval s G x y

def put3 (v : Nat → M) (y x G : M) :=
  update (update (update v 0 y) 1 x) 2 G

/-- A node's immediate children, if any, are already present. -/
def Ready (D x : M) :=
  ∀ a b, x = s.pair a b → s.mem a D ∧ s.mem b D

def Agree (F G D : M) :=
  ∀ u w, s.mem u D → (Eval s F u w ↔ Eval s G u w)

def Sub (A B : M) := ∀ z, s.mem z A → s.mem z B

variable {s}

theorem existsGood (h : Models s) : ∃ H, Good s H := h.pairClosure

theorem decomp (h : Models s) {H : M} (hh : Good s H) (x : M) (hx : s.mem x H) :
    x = s.zero ∨ ∃ a b, s.mem a H ∧ s.mem b H ∧ x = s.pair a b := by
  obtain ⟨D,hD⟩ : ∃ D, ∀ t, s.mem t D ↔ s.mem t H ∧
      (t = s.zero ∨ ∃ a b, s.mem a H ∧ s.mem b H ∧ t = s.pair a b) := by separate_fo h
  have hz := (hD _).mpr ⟨hh.1,.inl rfl⟩
  have hp (a b) (ha : s.mem a D) (hb : s.mem b D) : s.mem (s.pair a b) D := by
    have ha' := ((hD a).mp ha).1
    have hb' := ((hD b).mp hb).1
    exact (hD _).mpr ⟨hh.2.1 _ _ ha' hb',.inr ⟨a,b,ha',hb',rfl⟩⟩
  exact ((hD _).mp (hh.2.2.2 D hz hp x hx)).2

theorem pairBox (h : Models s) (A B : M) :
    ∃ U, ∀ x y, s.mem x A → s.mem y B → Eval s U x y := by
  obtain ⟨W,hw⟩ := h.binUnion A B
  obtain ⟨P,hp⟩ := h.power W
  obtain ⟨Q,hq⟩ := h.power P
  refine ⟨Q,fun x y hx hy => (hq _).mpr ?_⟩
  intro p hmem
  refine (hp _).mpr fun t ht => (hw _).mpr ?_
  rcases (h.kap x y _).mp hmem with e|e
  · rcases (e _).mp ht with rfl|rfl <;> exact .inl hx
  · rcases (e _).mp ht with rfl|rfl
    · exact .inl hx
    · exact .inr hy

end ZF.TreeRec
