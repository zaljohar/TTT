import Direct.Support
import Direct.Syntax

namespace Direct
noncomputable section

/-- A supported chain written in external coordinates on a common carrier. -/
structure Chain (G W : Type) [Group G] [MulAction G W] where
  rel : ℕ → W → W → Prop
  act : ℕ → G → Equiv.Perm W
  supp : ∀ n x, ∃ F : Set W, F.Finite ∧ ∀ g : G, (∀ w ∈ F, g • w = w) → act n g x = x
  stable : ∀ n g x y, rel n (act n g x) (act (n+1) g y) ↔ rel n x y
  ext : ∀ n y z, (∀ x, rel n x y ↔ rel n x z) → y = z
  close : ∀ n (P : W → Prop) (F : Set W), F.Finite →
    (∀ g : G, (∀ w ∈ F, g • w = w) → ∀ x, P (act n g x) ↔ P x) →
      ∃ y, ∀ x, rel n x y ↔ P x

variable {G W : Type} [Group G] [MulAction G W]

/-- Each finite increasing window is a consecutive block of some
supported chain, allowing a different change of coordinates per position. -/
def Windows (G : Type) {W : Type} [Group G] [MulAction G W]
    (E : ℕ → ℕ → W → W → Prop) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → ∀ n : ℕ,
    ∃ (C : Chain G W) (k : ℕ) (θ : ℕ → Equiv.Perm W),
      ∀ t < n, ∀ x y, E (s t) (s (t+1)) (θ t x) (θ (t+1) y) ↔ C.rel (k+t) x y
end
end Direct
