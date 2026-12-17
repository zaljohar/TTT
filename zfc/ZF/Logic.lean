import Mathlib.Logic.Function.Basic

/-! First-order language of sets, with names for the empty set and Kuratowski pair. -/
namespace ZF

structure Str (M : Type) where
  mem : M → M → Prop
  zero : M
  pair : M → M → M

inductive Term where
  | var (i : Nat)
  | zero
  | pair (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a b : Term)
  | imp (p q : Form)
  | ex (i : Nat) (p : Form)
  deriving DecidableEq, Repr

variable {M : Type}

def Term.eval (s : Str M) (v : Nat → M) : Term → M
  | .var i => v i
  | .zero => s.zero
  | .pair a b => s.pair (a.eval s v) (b.eval s v)

def Form.eval (s : Str M) (v : Nat → M) : Form → Prop
  | .bot => False
  | .eq a b => a.eval s v = b.eval s v
  | .mem a b => s.mem (a.eval s v) (b.eval s v)
  | .imp p q => p.eval s v → q.eval s v
  | .ex i p => ∃ x, p.eval s (Function.update v i x)

end ZF
