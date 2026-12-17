import Direct.Chains
import Direct.Profiles

/-! The interface between the graphical construction and restoration of gaps.
Only translations from a larger set of omissions to a smaller one are needed.
The chain maps at other indices are arbitrary. -/
noncomputable section
namespace Direct
open Profile
variable {G W : Type} [Group G] [MulAction G W]

def Intertwines (A B : Chain G W) (i j : ℕ) (f : Equiv.Perm W) : Prop :=
  ∀ g x, f (A.act i g x) = B.act j g (f x)

def Common (I J : Omit) (n : ℕ) : Prop := ∀ t ≤ n, seq I t = seq J t

structure Atlas (G W : Type) [Group G] [MulAction G W] where
  C : Omit → Chain G W
  π : Omit → Omit → ℕ → Equiv.Perm W
  α : ℕ → ℕ → Equiv.Perm W
  self : ∀ I, Good I → ∀ n x, π I I n x = x
  compose : ∀ I J K n, Good I → Good J → Good K → J ⊆ I → K ⊆ J →
    Common I J n → Common J K n → ∀ x, π J K n (π I J n x) = π I K n x
  link : ∀ I J n, Good I → Good J → J ⊆ I → Common I J (n+1) →
    ∀ x y, (C J).rel n (π I J n x) (π I J (n+1) y) ↔ (C I).rel n x y
  transport : ∀ i j K, 1 ≤ i → i+1 < j → (∀ a ∈ K, j < a) →
    Intertwines (C (gap i j ∪ K)) (C K) (i+1) j
      ((π (gap i j ∪ K) (gap i j) (i+1)).trans ((α i j).trans (π K ∅ j).symm))

/-- The membership links are fixed before examining any selection. -/
def Atlas.E (A : Atlas G W) (i j : ℕ) (x y : W) : Prop :=
  if i = 0 then (A.C ∅).rel (j-1) x y
  else if j = i+1 then (A.C ∅).rel i x y
  else (A.C (gap i j)).rel i ((A.π (gap i j) ∅ i).symm x) ((A.α i j).symm y)

end Direct
