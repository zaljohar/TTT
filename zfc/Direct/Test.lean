import Direct.Syntax
import Mathlib.Tactic.DeriveCountable

/-! An auxiliary one-sorted language naming every ordered pair of labels.
Homogeneity for this larger language also covers all typed formulas. -/
namespace Direct
universe u
variable {M : Type u}

inductive Test where
  | bot
  | eq (x y : ℕ)
  | rel (i j x y : ℕ)
  | imp (p q : Test)
  | ex (x : ℕ) (p : Test)
deriving Countable

def Test.eval (E : ℕ → ℕ → M → M → Prop) (v : ℕ → M) : Test → Prop
  | .bot => False
  | .eq x y => v x = v y
  | .rel i j x y => E i j (v x) (v y)
  | .imp p q => p.eval E v → q.eval E v
  | .ex x p => ∃ a, p.eval E (Function.update v x a)

def Test.shift : Test → Test
  | .bot => .bot
  | .eq x y => .eq x y
  | .rel i j x y => .rel (i+1) (j+1) x y
  | .imp p q => .imp p.shift q.shift
  | .ex x p => .ex x p.shift

def Ramsey.Ambiguous (E : ℕ → ℕ → M → M → Prop) : Prop :=
  ∀ p : Test, ((∀ v, p.eval E v) ↔ ∀ v, p.shift.eval E v)

end Direct
