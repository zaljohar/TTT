import Direct.Support
import Mathlib.Data.Set.Card

/-!
The stabilizers realized in one supported power. The arguments use only
finite extension and the extension of partial colour-preserving isomorphisms.
-/
noncomputable section
namespace Direct
open scoped Pointwise
open MulAction
universe u

structure GraphLaws (G W C : Type u) [Group G] [MulAction G W] (colour : W → C)
    (edge : W → W → Prop) (allow : C → C → Prop) : Prop where
  symm : Symmetric edge
  irrefl : ∀ x, ¬ edge x x
  allowed : ∀ x y, edge x y → allow (colour x) (colour y)
  colour_smul : ∀ (g : G) x, colour (g • x) = colour x
  edge_smul : ∀ (g : G) x y, edge (g • x) (g • y) ↔ edge x y
  fresh : ∀ (A : Set W), A.Finite → ∀ (c : C) (p : W → Prop),
      ∃ x : W, x ∉ A ∧ colour x = c ∧ ∀ y ∈ A, edge x y ↔ allow c (colour y) ∧ p y
  extend : ∀ (f : W → W) (A : Set W), A.Finite → Set.InjOn f A →
      (∀ x ∈ A, colour (f x) = colour x) →
      (∀ x ∈ A, ∀ y ∈ A, edge (f x) (f y) ↔ edge x y) →
      ∃ g : G, ∀ x ∈ A, g • x = f x

end Direct
