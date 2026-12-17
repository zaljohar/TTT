import Direct.Test
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic

namespace Direct

/-- Countable saturation in the common-carrier presentation. Each test
can have its own parameters and its own index for the variable being
realized. The countable index type is allowed to be empty. -/
def Saturated {M : Type} (E : ℕ → ℕ → M → M → Prop) : Prop :=
  ∀ {ι : Type} [Countable ι] (p : ι → Test) (v : ι → ℕ → M) (i : ι → ℕ),
    (∀ F : Finset ι, ∃ x, ∀ a ∈ F, (p a).eval E (Function.update (v a) (i a) x)) →
    ∃ x, ∀ a, (p a).eval E (Function.update (v a) (i a) x)

end Direct
