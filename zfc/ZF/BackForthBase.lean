import ZF.TheoryNat
import ZF.AutoSep

/-!
# Back and forth on a set of partial relations

A time is a von Neumann natural number in the ambient first-order model.
No external enumeration of that model or of any of its sets is needed.
A partial relation may already contain infinitely many ordered pairs.
-/

namespace ZF.BackForth
open Stage
variable {M : Type} (s : Str M)

def Sub (f g : M) := ∀ p, s.mem p f → s.mem p g

def Times (T X : M) :=
  ∀ x, s.mem x X → ∃ i, Num s i ∧ Graph s T i x

def Extends (F X Y T i f g : M) :=
  s.mem g F ∧ Sub s f g ∧
  (∀ x, s.mem x X → Graph s T i x → ∃ y, s.mem y Y ∧ Graph s g x y) ∧
  (∀ y, s.mem y Y → Graph s T i y → ∃ x, s.mem x X ∧ Graph s g x y)

def Extensions (F X Y T : M) :=
  ∀ i, Num s i → ∀ f, s.mem f F → ∃ g, Extends s F X Y T i f g

def Total (F X Y P g : M) :=
  Sub s P g ∧
  (∀ x, s.mem x X → ∃ y, s.mem y Y ∧ Graph s g x y) ∧
  (∀ y, s.mem y Y → ∃ x, s.mem x X ∧ Graph s g x y) ∧
  (∀ p q, s.mem p g → s.mem q g → ∃ f, s.mem f F ∧ s.mem p f ∧ s.mem q f)

def Principle :=
  ∀ F X Y P T, s.mem P F → Times s T X → Times s T Y →
    Extensions s F X Y T → ∃ g, Total s F X Y P g

def sentence : Sentence Principle := by reify_fo

end ZF.BackForth
