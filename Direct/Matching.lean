import Direct.CodeTower
import Direct.Tower
import Direct.Orbits
import Direct.Framework
import Direct.Profiles

/-! Exact counts at every selected rank, the common external cardinality,
and equivariant matching across each gap. -/
namespace Direct.Rays
noncomputable section
open Cardinal Profile OrbitTheory
open scoped Pointwise

variable (R : Rays)

private theorem bMono : Monotone b := by
  apply monotone_nat_of_le_succ
  intro n
  exact (Cardinal.cantor (b n)).le

theorem b_ge (n : ℕ) : ℵ₀ ≤ b n := bMono (Nat.zero_le n)

/-- Visible colours include precisely the split endpoint families below
the next selected label. -/
def visible (I : Omit) (t : ℕ) : Set R.C :=
  {c | p I (R.ray c) - t ≤ R.lev c}

lemma visibleCount (I : Omit) (t : ℕ) :
    #(R.visible I t) = (if seq I (t+1) ≤ 2 then ℵ₀ else b (seq I (t+1)-1)) := by
  apply R.palette (fun l => p I l - t) (seq I (t+1)) (by have := le_seq I (t+1); omega)
  intro l _
  rw [← p_lt_iff]
  omega

lemma visibleInf (I : Omit) (t : ℕ) : ℵ₀ ≤ #(R.visible I t) := by
  rw [R.visibleCount]
  split
  · exact le_rfl
  · exact b_ge _

lemma countStep (I : Omit) (n : ℕ) :
    max (2 ^ b (seq I (n+1)-1)) #(R.visible I (n+1)) =
        b (seq I (n+1+1)-1) := by
  have h' := le_seq I (n+1)
  have h : seq I (n+1) < seq I (n+1+1) := strict I (Nat.lt_succ_self _)
  have e : 2 ^ b (seq I (n+1)-1) = b (seq I (n+1)) := by
    change b (seq I (n+1)-1+1) = _
    congr 1
    omega
  rw [e, R.visibleCount]
  split
  · rw [max_eq_left (b_ge _)]
    congr 1
    omega
  · exact max_eq_right (bMono (by omega))


lemma ballColours (I : Omit) (n : ℕ) :
    R.ball I n = R.colour ⁻¹' (R.visible I n) := rfl

lemma baseOrbits (I : Omit) (hI : Good I) :
    #(Orbs R.G (R.Rank I 0)) = b (seq I 1 - 1) := by
  have h := base_count R.laws (B := R.region (p I)) (P := R.visible I 0)
    (by rfl) (R.region_smul_val _)
  rw [R.visibleCount, seq_one hI] at h
  rw [seq_one hI]
  exact h

lemma baseSize (I : Omit) : #(R.Rank I 0) = #R.W := by
  change #(R.region (p I)) = _
  apply le_antisymm (mk_subtype_le _)
  haveI := aleph0_le_mk_iff.mp (R.visibleInf I 0)
  obtain ⟨c,hc⟩ := Classical.choice (inferInstance : Nonempty (R.visible I 0))
  rw [← R.large c]
  let f : {x : R.W // R.colour x = c} → R.region (p I) := fun x =>
    ⟨x.val,by
      change p I (R.ray (R.colour x.val)) ≤ R.lev (R.colour x.val)
      rw [x.property]
      exact hc⟩
  apply mk_le_of_injective (f := f)
  intro x y e
  have he := congrArg Subtype.val e
  exact Subtype.ext he

lemma increaseSize (I : Omit) (n : ℕ) :
    #(R.Rank I n) ≤ #(R.Rank I (n+1)) := by
  have bySingle (x : R.Rank I n) : HasSupport R.G R.W ({x} : Set (R.Rank I n)) := by
    obtain ⟨F,hf,hx⟩ := R.hs I n x
    refine ⟨F,hf,fun g hg => ?_⟩
    rw [Set.smul_set_singleton,hx g hg]
  let f : R.Rank I n → SPow R.G R.W (R.Rank I n) := fun x => ⟨{x},bySingle x⟩
  apply mk_le_of_injective (f := f)
  intro x y h
  exact Set.singleton_injective (congrArg Subtype.val h)

lemma ballMatch (i j : ℕ) (hi : 1 ≤ i) (hj : i+1 < j) :
    R.ball (gap i j) (i+1) = R.ball ∅ j :=
  congrArg R.region (funext (ball_gap_eq hi (by omega : i < j)))


/-- The orbit count at position n is fixed by the next selected tier.
The recurrence is applied at the exact radius required by that position. -/
theorem rankOrbits (I : Omit) (hI : Good I) (n : ℕ) :
    #(Orbs R.G (R.Rank I n)) = b (seq I (n+1) - 1) := by
  induction n with
  | zero => exact R.baseOrbits I hI
  | succ t ih =>
    have ht : ℵ₀ ≤ #(Orbs R.G (R.Rank I t)) := ih.symm ▸ b_ge (seq I (t+1)-1)
    obtain ⟨f,hi,he⟩ := R.rankCode I (t+1)
    have h := recurrence R.laws (R.ballColours I (t+1)) ht
      (R.hs I t) (R.visibleInf I (t+1)) (R.covered I (t+1)) f hi he
    rw [ih] at h
    exact h.trans (R.countStep I t)

/-- All comparison ranks have the same external size as the whole graph. -/
theorem rankCard (I : Omit) (hI : Good I) (n : ℕ) : #(R.Rank I n) = #R.W := by
  have count := R.rankOrbits I hI
  induction n with
  | zero => exact R.baseSize I
  | succ n ih =>
    have hW : ℵ₀ ≤ #R.W := R.size 0
    have upper := count_spow R.laws (by rw [count n];exact b_ge _ :
        ℵ₀ ≤ #(Orbs R.G (R.Rank I n))) (R.hs I n) hW
    have h1 : ℵ₀ ≤ 2 ^ #(Orbs R.G (R.Rank I n)) := by
      rw [count]
      exact b_ge (seq I (n+1) - 1 + 1)
    have h2 : 2 ^ #(Orbs R.G (R.Rank I n)) ≤ #R.W := by
      rw [count]
      exact R.size (seq I (n+1) - 1 + 1)
    rw [Cardinal.mul_eq_max hW h1,max_eq_left h2] at upper
    exact le_antisymm upper (ih.symm.le.trans (R.increaseSize I n))

/-- On the two sides of a skipped interval, the upper ranks have
identical multiplicities for every stabilizer. -/
theorem matchRanks
    (i j : ℕ) (hi : 1 ≤ i) (hj : i+1 < j) :
    ∃ e : R.Rank (gap i j) (i+1) ≃ R.Rank ∅ j, ∀ g : R.G, ∀ x, e (g • x) = g • e x := by
  cases j with
  | zero => omega
  | succ k =>
    have hL := R.rankOrbits (gap i (k+1)) (good_gap hi _) i
    rw [seq_gap hi (by omega : i < k+1)] at hL
    have hR := R.rankOrbits ∅ good_empty k
    rw [seq_empty] at hR
    have hc := R.covered ∅ (k+1)
    have hr := R.realized ∅ k (by omega)
    rw [← R.ballMatch i (k+1) hi hj] at hc hr
    exact match_spow R.laws (by rw [hL]; exact b_ge _) (hL.trans hR.symm)
      (R.hs _ _) (R.hs _ _) (R.covered _ _) hc (R.realized _ i hi) hr

end
end Direct.Rays
