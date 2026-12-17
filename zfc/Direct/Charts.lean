import Direct.Atlas
import Direct.Tower

/-! Change of coordinates for each supported tower. All the actual tiers
can be identified externally with the common carrier of vertices. -/
noncomputable section
namespace Direct
open Profile

theorem Common.cut {I J : Omit} {m n : ℕ} (e : Common I J n) (h : m ≤ n) :
    Common I J m := fun k hk => e k (hk.trans h)

theorem Common.trans {I J K : Omit} {n : ℕ} (e : Common I J n) (f : Common J K n) :
    Common I K n := fun k hk => (e k hk).trans (f k hk)

/-- Only the two bijection statements of pages 7–9 are needed to
turn the intrinsic towers into externally coordinated chains. -/
structure Charts (R : Rays) where
  c : ∀ I : Omit, Good I → ∀ n, R.W ≃ R.Rank I n
  a : ∀ i j : ℕ, 1 ≤ i → i+1 < j → R.Rank (gap i j) (i+1) ≃ R.Rank ∅ j
  inter : ∀ i j hi hj (g : R.G) x, a i j hi hj (g • x) = g • a i j hi hj x

namespace Charts
variable {R : Rays} (D : Charts R)

def chain (I : Omit) : Chain R.G R.W := by
  classical
  exact if h : Good I then (R.base I).asChain R.W (D.c I h) (R.hs I)
    else (R.base ∅).asChain R.W (D.c ∅ good_empty) (R.hs ∅)

lemma rel (I : Omit) (h : Good I) (n : ℕ) (x y : R.W) :
    (D.chain I).rel n x y ↔
      (R.base I).inc R.W n (D.c I h n x) (D.c I h (n+1) y) := by
  rw [chain, dif_pos h]
  rfl

lemma act (I : Omit) (h : Good I) (n : ℕ) (g : R.G) (x : R.W) :
    D.c I h n ((D.chain I).act n g x) = g • D.c I h n x := by
  rw [chain, dif_pos h]
  exact (D.c I h n).apply_symm_apply _

def alpha (i j : ℕ) : Equiv.Perm R.W :=
  if h : 1 ≤ i ∧ i+1 < j then
    (D.c (gap i j) (good_gap h.1 j) (i+1)).trans
      ((D.a i j h.1 h.2).trans (D.c ∅ good_empty j).symm)
  else Equiv.refl _

lemma alpha_apply (i j : ℕ) (hi : 1 ≤ i) (hj : i+1 < j) (x : R.W) :
    D.c ∅ good_empty j (D.alpha i j x) =
      D.a i j hi hj (D.c (gap i j) (good_gap hi j) (i+1) x) := by
  rw [alpha, dif_pos (And.intro hi hj)]
  exact (D.c ∅ good_empty j).apply_symm_apply _

end Charts
end Direct
