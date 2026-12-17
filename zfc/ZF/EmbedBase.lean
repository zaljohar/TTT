import ZF.Rules
import Direct.Calculus

/-! Coding the external calculus in a free algebra of pair terms. -/
namespace ZF.Code
open Direct.DB
variable {M : Type} (s : Str M)

structure Free : Prop where
  inj : ∀ {a b c d}, s.pair a b = s.pair c d ↔ a = c ∧ b = d
  ne : ∀ a b, s.pair a b ≠ s.zero

def numCode : Nat → M
  | 0 => o s
  | i+1 => su s (numCode i)

def fmCode : Formula → M
  | .bot => o s
  | .eq i j => eqF s (numCode s i) (numCode s j)
  | .mem i j => memF s (numCode s i) (numCode s j)
  | .imp p q => impF s (fmCode p) (fmCode q)
  | .ex p => exF s (fmCode p)

def ctxCode : List Formula → M
  | [] => o s
  | p :: Γ => c s (fmCode s p) (ctxCode Γ)

variable {s} (h : Free s)
include h
theorem Free.num_inj : Function.Injective (numCode s) := by
  intro i j e
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact False.elim (h.ne _ _ e.symm)
  | succ i ih =>
    cases j with
    | zero => exact False.elim (h.ne _ _ e)
    | succ j =>
      exact congrArg Nat.succ (ih (j := j) (h.inj.mp e).1)
end ZF.Code
