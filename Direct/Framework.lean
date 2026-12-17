import Direct.GraphLaws
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace Direct
open Cardinal
noncomputable section

def b : ℕ → Cardinal.{0}
| 0 => ℵ₀
| n+1 => 2 ^ b n

/-- Data supplied by a single countable family of coloured rays. -/
structure Rays where
  G : Type
  W : Type
  C : Type
  [grp : Group G]
  [act : MulAction G W]
  colour : W → C
  edge : W → W → Prop
  allow : C → C → Prop
  laws : GraphLaws G W C colour edge allow
  ray : C → ℕ
  lev : C → ℕ
  next : C → C
  next_ray : ∀ c, ray (next c) = ray c
  next_lev : ∀ c, lev (next c) = lev c + 1
  next_allow : ∀ c, allow (next c) c
  allowed : ∀ c d, allow c d → ray c = ray d ∧ lev c ≤ lev d + 1
  pos : ∀ c d, ray c = ray d → lev c = lev d → 0 < lev c → c = d
  shift : W → W
  inj : Function.Injective shift
  shift_col : ∀ x, colour (shift x) = next (colour x)
  onto : ∀ y, 0 < lev (colour y) → ∃ x, shift x = y
  shift_edge : ∀ x y, edge (shift x) (shift y) ↔ edge x y
  large : ∀ c, #({x : W // colour x = c}) = #W
  size : ∀ l, b l ≤ #W
  inhabited : Nonempty C
  palette : ∀ (p : ℕ → ℕ) (n : ℕ), 0 < n →
    (∀ l, 2 ≤ l → (p l = 0 ↔ l < n)) →
    #({c : C // p (ray c) ≤ lev c}) = (if n ≤ 2 then ℵ₀ else b (n-1))

attribute [instance] Rays.grp Rays.act
end
end Direct
