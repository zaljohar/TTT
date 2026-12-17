import Direct.Power
import Direct.Profiles
import Direct.Shifts

/-! Supported powers of the vertex tails and the radius of a support. -/
noncomputable section
namespace Direct.Rays
open Profile Locality
variable (R : Rays)

def base (I : Omit) : Space R.G := ⟨↥(R.region (p I))⟩

abbrev Rank (I : Omit) (n : ℕ) := (R.base I).T R.W n

def ball (I : Omit) (n : ℕ) := R.region (fun l => p I l - n)

theorem covered (I : Omit) (n : ℕ) : Covered R.G (R.ball I n) (R.Rank I n) := by
  induction n with
  | zero => exact R.base_covered (p I)
  | succ n ih => exact covered_step ih (R.separate (p I) n)

theorem hs (I : Omit) (n : ℕ) (x : R.Rank I n) : HasSupport R.G R.W x := by
  obtain ⟨F, fin, _, hf⟩ := R.covered I n x
  exact ⟨F, fin, hf⟩
end Direct.Rays
