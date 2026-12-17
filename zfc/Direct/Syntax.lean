import Mathlib.Logic.Function.Basic
import Mathlib.Order.Monotone.Basic

/-! # First-order schemes

Variables are natural numbers. Bound variables may be chosen fresh throughout
a formula. A stratification assigns a natural number to each variable name,
with equalities at equal types and membership raising the type by one.
The primitives false, implication and existential quantification are complete
for classical first-order logic. The witness in the comprehension scheme is
external to its defining formula.
-/
namespace Direct
universe u
variable {M : Type u}

inductive Form where
  | bot
  | eq (i j : ℕ)
  | mem (i j : ℕ)
  | imp (p q : Form)
  | ex (i : ℕ) (p : Form)

def Form.Strat (t : ℕ → ℕ) : Form → Prop
  | .bot => True
  | .eq i j => t i = t j
  | .mem i j => t j = t i + 1
  | .imp p q => p.Strat t ∧ q.Strat t
  | .ex _ p => p.Strat t

def Form.eval (E : ℕ → ℕ → M → M → Prop) (t : ℕ → ℕ) (v : ℕ → M) : Form → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => E (t i) (t j) (v i) (v j)
  | .imp p q => p.eval E t v → q.eval E t v
  | .ex i p => ∃ x, p.eval E t (Function.update v i x)

def Form.holds (R : M → M → Prop) (v : ℕ → M) (p : Form) : Prop :=
  p.eval (fun _ _ => R) (fun _ => 0) v

/-- Tangled type theory indexed by the naturals. The tiers are copies of
one carrier; this is convenient when all tiers are externally equipollent. -/
structure TTT (E : ℕ → ℕ → M → M → Prop) : Prop where
  ext : ∀ (i j : ℕ), i < j → ∀ y z, (∀ x, E i j x y ↔ E i j x z) → y = z
  comp : ∀ (s t : ℕ → ℕ), StrictMono s → ∀ (v : ℕ → M) (p : Form),
    p.Strat t → ∀ (i : ℕ), ∃ y, ∀ x,
      E (s (t i)) (s (t i + 1)) x y ↔ p.eval E (s ∘ t) (Function.update v i x)

/-- Untyped extensionality and all instances of stratified comprehension
with arbitrary parameters. There is no restriction on the number of types. -/
structure NF (R : M → M → Prop) : Prop where
  ext : ∀ y z, (∀ x, R x y ↔ R x z) → y = z
  comp : ∀ (v : ℕ → M) (p : Form), (∃ t, p.Strat t) → ∀ (i : ℕ),
    ∃ y, ∀ x, R x y ↔ p.holds R (Function.update v i x)

end Direct
