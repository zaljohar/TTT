import Prop87.Sets

/-! Cardinalities in Proposition 8.7. All powers and unions below are
ordinary set operations. In particular, the product calculation uses
injectivity of the actual Kuratowski codes. -/

noncomputable section
namespace ZF.TypeCardinal
open Cardinal Ordinal ZFSet

/-- Counting coded pairs by the product of the two underlying types. -/
theorem prod_card (A B : ZFSet.{0}) : (A.prod B).card = A.card * B.card := by
  let f : ↥A × ↥B → ↥(A.prod B) := fun x =>
    ⟨ZFSet.pair x.1.val x.2.val, pair_mem_prod.mpr ⟨x.1.property, x.2.property⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have e : ZFSet.pair x.1.val x.2.val = ZFSet.pair y.1.val y.2.val :=
        congrArg Subtype.val h
      obtain ⟨ha, hb⟩ := pair_inj.mp e
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · rintro ⟨z, hz⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp hz
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Cardinal.lift_inj.{0,1}, Cardinal.lift_mul, ← cardinalMk_coe_sort,
    ← cardinalMk_coe_sort, ← cardinalMk_coe_sort]
  simpa using (mk_congr (Equiv.ofBijective f hf)).symm

/-- A countable union has the supremum size if that supremum is infinite.
Disjointness is unnecessary. -/
private theorem count_union {A : ℕ → ZFSet.{0}} {κ : Cardinal.{0}}
    (h : (⨆ i, (A i).card) = κ) (hk : ℵ₀ ≤ κ) :
    (⋃ i, A i).card = κ := by
  refine le_antisymm ?_ (h.symm.le.trans iSup_card_le_card_iUnion)
  have upper := lift_card_iUnion_le_sum_card (f := A)
  rw [Cardinal.lift_uzero, sum_eq_iSup_of_mk_le_iSup, h] at upper
  · exact upper
  · rw [mk_nat]
  · rw [mk_nat, h]
    exact hk

private theorem absorb_union {A B : ZFSet.{0}} (hb : ℵ₀ ≤ B.card)
    (h : A.card ≤ B.card) : (A ∪ B).card = B.card := by
  apply le_antisymm (card_union_le.trans_eq (Cardinal.add_eq_right hb h))
  exact card_mono (fun _ hx => ZFSet.mem_union.mpr (.inr hx))

theorem natural_card : N.card = ℵ₀ := by simp [N]

theorem basic_card : basic.card = ℵ₀ := by
  rw [basic, prod_card, card_singleton, one_mul, prod_card, natural_card,
    Cardinal.mul_eq_self le_rfl]

theorem extra_card (n : ℕ) : (extra n).card = beth ((n + 2 : ℕ) : Ordinal) := by
  have h : N.card = beth 0 := natural_card.trans beth_zero.symm
  rw [extra, prod_card, card_singleton, one_mul, prod_card, card_singleton, one_mul,
    BethCardinal.stage_card h, zero_add]

/-- Omitting the first two rays from the extra colours leaves the same supremum. -/
theorem palette_card : palette.card = beth ω := by
  have cofinal : (⨆ n : ℕ, ((n + 2 : ℕ) : Ordinal.{0})) = ω := by
    refine le_antisymm (ciSup_le fun n => (natCast_lt_omega0 _).le) ?_
    rw [← iSup_natCast]
    apply ciSup_le
    intro n
    exact (Nat.cast_le.mpr (Nat.le_add_right n 2)).trans
      (le_ciSup Ordinal.bddAbove_of_small n)
  have lim : (⨆ n : ℕ, (extra n).card) = beth ω := by
    simp_rw [extra_card]
    rw [← cofinal, isNormal_beth.leftOrdContinuous.map_ciSup Ordinal.bddAbove_of_small]
  have he := count_union lim (aleph0_le_beth _)
  have hb : ℵ₀ ≤ (⋃ n, extra n).card := he.symm ▸ aleph0_le_beth _
  rw [palette, absorb_union hb (basic_card.le.trans hb), he]

/-- For any infinite address set, all tests (subsets) occur independently
of the colour and address. -/
theorem points_card (t : ℕ) (D : ZFSet.{0}) (hd : ℵ₀ ≤ D.card) :
    (points t D).card = max (beth ω) (2 ^ D.card) := by
  have h := Cardinal.cantor D.card
  rw [points, prod_card, card_singleton, one_mul, prod_card, palette_card, prod_card,
    card_powerset, Cardinal.mul_eq_max hd (hd.trans h.le), max_eq_right h.le,
    Cardinal.mul_eq_max (aleph0_le_beth _) (hd.trans h.le)]

theorem address_infinite (t : ℕ) : ℵ₀ ≤ (address t).card := by
  induction t with
  | zero => exact natural_card.ge
  | succ t ih =>
    rw [address]
    exact ih.trans (card_mono (fun _ hx => ZFSet.mem_union.mpr (.inl hx)))

theorem address_succ_card (t : ℕ) : (address (t + 1)).card = (slice t).card := by
  have h : (address t).card ≤ (slice t).card := by
    rw [slice, points_card _ _ (address_infinite t)]
    exact (Cardinal.cantor _).le.trans (le_max_right _ _)
  rw [address]
  exact absorb_union ((address_infinite t).trans h) h

theorem slice_card (t : ℕ) : (slice t).card = beth (ω + t) := by
  induction t with
  | zero =>
    rw [slice, points_card _ _ (address_infinite 0), address, natural_card,
      Nat.cast_zero, add_zero, max_eq_left]
    rw [← beth_zero, ← beth_add_one, zero_add]
    exact beth_le_beth.mpr one_lt_omega0.le
  | succ t ih =>
    rw [slice, points_card _ _ (address_infinite _), address_succ_card, ih, Nat.cast_succ,
      ← add_assoc, ← beth_add_one]
    exact max_eq_right (beth_le_beth.mpr (le_self_add.trans le_self_add))

/-- Count the common carrier before Transfer. -/
theorem carrier_card : carrier.card = beth (ω * 2) := by
  apply count_union _ (aleph0_le_beth _)
  simp_rw [slice_card]
  rw [Ordinal.mul_two, ← iSup_add_natCast, isNormal_beth.leftOrdContinuous.map_ciSup
    Ordinal.bddAbove_of_small]

end ZF.TypeCardinal
