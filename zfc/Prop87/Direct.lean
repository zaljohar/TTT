import Direct.Assembly
import Direct.Rays
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Exact type cardinalities in the direct tangled model

Proposition 8.7, for the actual palette and vertices of `realRays`.
Time slices refer to the auxiliary graph. Every sort of the resulting
tangled structure uses the entire vertex type as its domain.
-/
noncomputable section

namespace Direct.Realization
open Cardinal Ordinal

private theorem b_eq_beth (n : ℕ) : b n = beth n := by
  induction n with
  | zero => simp [b]
  | succ n ih => rw [b, ih, Nat.cast_succ, beth_add_one]

/-- The extra colours on rays numbered at least two form a cofinal
family of finite beth sizes. -/
theorem card_extra : #Extra = beth ω := by
  have : Nonempty {l : ℕ // 2 ≤ l} := ⟨⟨2, le_rfl⟩⟩
  have hi : (⨆ i : {l : ℕ // 2 ≤ l}, #(B i.val)) = beth ω := by
    simp_rw [card_B, b_eq_beth]
    refine le_antisymm (ciSup_le fun i => beth_le_beth.mpr (natCast_lt_omega0 i.val).le) ?_
    rw [← iSup_natCast, isNormal_beth.leftOrdContinuous.map_ciSup Ordinal.bddAbove_of_small]
    refine ciSup_le fun n => le_trans ?_ (le_ciSup Cardinal.bddAbove_of_small
      (⟨n + 2, by omega⟩ : {l : ℕ // 2 ≤ l}))
    exact beth_le_beth.mpr (Nat.cast_le.mpr (Nat.le_add_right n 2))
  have hn : #({l : ℕ // 2 ≤ l}) = ℵ₀ := by
    refine le_antisymm mk_le_aleph0 ?_
    rw [← mk_nat]
    exact mk_le_of_injective (f := fun n : ℕ => (⟨n + 2, by omega⟩ : {l : ℕ // 2 ≤ l}))
      (fun _ _ h => Nat.add_right_cancel (congrArg Subtype.val h))
  rw [Extra, mk_sigma, sum_eq_iSup_of_mk_le_iSup hn.ge (by rw [hi, hn]; exact aleph0_le_beth _)]
  exact hi

theorem card_palette : #Palette = beth ω := by
  rw [Palette, mk_sum, mk_prod, card_extra]
  simp only [Cardinal.lift_id, mk_nat, aleph0_mul_aleph0]
  exact Cardinal.add_eq_right (aleph0_le_beth _) (aleph0_le_beth _)

private abbrev Fields (t : ℕ) :=
  Palette × Layer.Tape Palette t × (Layer.Tape Palette t → Prop)

/-- All three fields vary independently for a fixed time. -/
private def sliceEquiv (t : ℕ) : {v : W // v.time = t} ≃ Fields t where
  toFun v := ⟨v.val.colour, v.property ▸ v.val.tag, v.property ▸ v.val.test⟩
  invFun p := ⟨⟨t, p.1, p.2.1, p.2.2⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨k, c, a, f⟩, h⟩
    change k = t at h
    subst k
    rfl
  right_inv := by intro p; rfl

private theorem card_fields_formula (t : ℕ) (ht : ℵ₀ ≤ #(Layer.Tape Palette t)) :
    #(Fields t) = max (beth ω) (2 ^ #(Layer.Tape Palette t)) := by
  rw [Fields, mk_prod, mk_prod, mk_arrow, mk_Prop, card_palette]
  simp only [Cardinal.lift_id]
  have h := (Cardinal.cantor #(Layer.Tape Palette t)).le
  rw [Cardinal.mul_eq_max ht (ht.trans h), max_eq_right h,
    Cardinal.mul_eq_max (aleph0_le_beth _) (ht.trans h)]

/-- Adding a time slice to the previous tape gives an address space
with the same cardinality as that slice. -/
private theorem card_tape_succ (t : ℕ) (ht : ℵ₀ ≤ #(Layer.Tape Palette t)) :
    #(Layer.Tape Palette (t + 1)) = #(Fields t) := by
  rw [Layer.Tape, mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  change #(Layer.Tape Palette t) + #(Fields t) = _
  rw [card_fields_formula t ht]
  have h := (Cardinal.cantor #(Layer.Tape Palette t)).le.trans
    (le_max_right (beth ω) _)
  exact Cardinal.add_eq_right (ht.trans h) h

private theorem card_fields (t : ℕ) :
    #(Fields t) = beth (ω + t) ∧ ℵ₀ ≤ #(Layer.Tape Palette t) := by
  induction t with
  | zero =>
    have e : #(Layer.Tape Palette 0) = ℵ₀ := by rw [Layer.Tape, mk_uLift, Cardinal.lift_id, mk_nat]
    refine ⟨?_, e.ge⟩
    rw [card_fields_formula 0 e.ge, e, Nat.cast_zero, add_zero, max_eq_left]
    rw [← beth_zero, ← beth_add_one, zero_add]
    exact beth_le_beth.mpr (by simpa using (natCast_lt_omega0.{0} 1).le)
  | succ t ih =>
    have e := (card_tape_succ t ih.2).trans ih.1
    have h := (aleph0_le_beth _).trans_eq e.symm
    refine ⟨?_, h⟩
    rw [card_fields_formula _ h, e, Nat.cast_succ, ← add_assoc, beth_add_one, max_eq_right]
    exact (beth_le_beth.mpr (le_self_add : ω ≤ ω + (t : Ordinal.{0}))).trans
      (Cardinal.cantor _).le

theorem card_slice (t : ℕ) : #{v : W // v.time = t} = beth (ω + t) :=
  (mk_congr (sliceEquiv t)).trans (card_fields t).1

theorem card_vertices : #W = beth (ω * 2) := by
  have hi : (⨆ t : ℕ, #{v : W // v.time = t}) = beth (ω * 2) := by
    simp_rw [card_slice]
    rw [Ordinal.mul_two, ← iSup_add_natCast, isNormal_beth.leftOrdContinuous.map_ciSup
      Ordinal.bddAbove_of_small]
  rw [← mk_congr (Equiv.sigmaFiberEquiv (fun v : W => v.time)), mk_sigma,
    sum_eq_iSup_of_mk_le_iSup mk_nat.ge (by rw [mk_nat, hi]; exact aleph0_le_beth _)]
  exact hi

/-- Proposition 8.7 on the original objects of the direct construction. -/
theorem proposition_8_7 :
    #Palette = beth ω ∧
    (∀ t : ℕ, #{v : W // v.time = t} = beth (ω + t)) ∧
    #W = beth (ω * 2) :=
  ⟨card_palette, card_slice, card_vertices⟩

end Direct.Realization

namespace Direct
open Cardinal Ordinal

/-- The constructed membership relations satisfy full TTT on the
common carrier of exactly this size, before passing to a quotient. -/
theorem ttt_exact_cardinality :
    TTT realRays.membership ∧ #(realRays.W) = beth (ω * 2) :=
  ⟨realRays.tangled, Realization.card_vertices⟩

/-- Even before identifying ranks with the common vertex type,
each supported rank in every admissible tower has this cardinal. -/
theorem rank_exact_cardinality (I : Profile.Omit) (hI : Profile.Good I) (n : ℕ) :
    #(realRays.Rank I n) = beth (ω * 2) :=
  (realRays.rankCard I hI n).trans Realization.card_vertices

end Direct
