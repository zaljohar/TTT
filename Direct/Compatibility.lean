import Direct.Translation
import Direct.Charts

/-! Prefix compatibility (5), the common positive translation (9), and
the equivariance of (8), before changing to external coordinates. -/
noncomputable section
namespace Direct.Rays
open Profile Locality
variable (R : Rays)

theorem transCompose (I J K : Omit) (n : ℕ) (h : J ⊆ I) (k : K ⊆ J)
    (e : Common I J n) (f : Common J K n) (x : R.Rank I n) :
    R.transRank J K n k f (R.transRank I J n h e x) =
      R.transRank I K n (k.trans h) (e.trans f) x := by
  induction n with
  | zero =>
    apply Subtype.ext
    have hadd : (fun l => p K l - p I l) =
        fun l => (p J l - p I l) + (p K l - p J l) := by
      funext l
      have := p_anti h l
      have := p_anti k l
      omega
    change Subtype.val (show R.region (p K) from
      R.transRank J K 0 k f (R.transRank I J 0 h e x)) =
      Subtype.val (show R.region (p K) from R.transRank I K 0 _ (e.trans f) x)
    erw [R.transBase J K k f, R.transBase I J h e, R.transBase I K (k.trans h) (e.trans f)]
    unfold tau
    rw [hadd, R.move_add]
  | succ n ih =>
    let e' := e.cut (Nat.le_succ n)
    let f' := f.cut (Nat.le_succ n)
    apply (R.base K).extensional R.W n
    intro y
    obtain ⟨z, rfl⟩ := (R.transRank I K n (k.trans h) (e'.trans f')).surjective y
    rw [R.transLink I K n _ _ (e'.trans f'), ← ih e' f' z,
        R.transLink J K n k f f', R.transLink I J n h e e']

theorem transSelf (I : Omit) (n : ℕ) (x : R.Rank I n) :
    R.transRank I I n (by exact Finset.Subset.refl _) (fun _ _ => rfl) x = x := by
  let r : I ⊆ I := Finset.Subset.refl _
  let c : Common I I n := fun _ _ => rfl
  exact (R.transRank I I n r c).injective (R.transCompose I I I n r r c c x)

/-- At the endpoint shared by two gaps the two appearances of the same
forward shift yield a single equivariant bijection. -/
theorem bridge (i j : ℕ) (K : Omit) (hi : 1 ≤ i) (hj : i+1 < j)
    (hk : ∀ a ∈ K, j < a)
    (a : R.Rank (gap i j) (i+1) ≃ R.Rank ∅ j)
    (ha : ∀ (g : R.G) x, a (g • x) = g • a x)
    (h : gap i j ⊆ gap i j ∪ K) (k : (∅ : Omit) ⊆ K)
    (u : Common (gap i j ∪ K) (gap i j) (i+1)) (v : Common K ∅ j)
    (g : R.G) (x : R.Rank (gap i j ∪ K) (i+1)) :
    let P := R.transRank (gap i j ∪ K) (gap i j) (i+1) h u
    let Q := R.transRank K ∅ j k v
    (P.trans (a.trans Q.symm)) (g • x) = g • (P.trans (a.trans Q.symm)) x := by
  have hlt : i < j := by omega
  have eqB : R.ball (gap i j ∪ K) (i+1) = R.ball K j :=
    congrArg R.region (funext (ball_eq hi hlt hk))
  have eqT : R.tau (gap i j ∪ K) (gap i j) = R.tau K ∅ :=
    congrArg R.move (funext (shift_eq hi hlt hk))
  have cx := R.covered (gap i j ∪ K) (i+1)
  have px := R.transAlong (gap i j ∪ K) (gap i j) (i+1) h u
  rw [eqB] at cx
  rw [eqB,eqT] at px
  exact conjugate cx (R.covered K j) px (R.transAlong K ∅ j k v)
    (R.forward (fun l => p ∅ l - p K l) (R.ball K j)) ha g x

end Direct.Rays
