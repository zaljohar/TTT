import Prop87

/-!
Statement checks under the original definitions. Writing ω + ω below
also guards against interchanging ordinal multiplication on the left
and on the right. No test in this file is an input to the proof export.
-/
open Cardinal Ordinal ZF.TypeCardinal

example : palette.card = beth ω ∧
    (∀ n : ℕ, (slice n).card = beth (ω + n)) ∧ carrier.card = beth (ω + ω) := by
  rw [← Ordinal.mul_two]
  exact ZF.TypeCardinal.proposition_8_7

example : Direct.TTT Direct.realRays.membership ∧
    #(Direct.Layer.Vertex Direct.Realization.Palette) = beth (ω + ω) := by
  rw [← Ordinal.mul_two]
  exact Direct.ttt_exact_cardinality

example (I : Direct.Profile.Omit) (h : Direct.Profile.Good I) (n : ℕ) :
    #(Direct.realRays.Rank I n) = beth (ω + ω) := by
  rw [← Ordinal.mul_two]
  exact Direct.rank_exact_cardinality I h n

example : (slice 0).card = beth ω ∧ (slice 1).card = beth (ω + 1) := by
  simp only [slice_card,Nat.cast_zero,add_zero,Nat.cast_one,and_self]

example (t : ℕ) : (slice t).card < carrier.card := by
  rw [slice_card,carrier_card,beth_lt_beth,Ordinal.mul_two]
  exact add_lt_add_right (natCast_lt_omega0 t) _

example : carrier.card ≠ beth (ω * 4) := comparison.1.ne
example : carrier.card ≠ beth ω := by
  rw [carrier_card,Ordinal.mul_two]
  exact (beth_lt_beth.mpr (lt_add_of_pos_right _ omega0_pos)).ne'

#check ZF.TypeCardinal.proposition_8_7
#check ZF.TypeCardinal.graph_cardinalities
#check ZF.TypeCardinal.concrete_graph
#check ZF.TypeCardinal.assembly_card
#check ZF.TypeCardinal.read_construction
#check ZF.TypeCardinal.comparison
#check Direct.Realization.proposition_8_7
#check Direct.ttt_exact_cardinality
#check Direct.rank_exact_cardinality
#check ZF.TypeCardinal.agreement
#print axioms ZF.TypeCardinal.proposition_8_7
#print axioms ZF.TypeCardinal.comparison
#print axioms ZF.TypeCardinal.reads_built
#print axioms ZF.TypeCardinal.graph_cardinalities
#print axioms ZF.TypeCardinal.concrete_graph
#print axioms ZF.TypeCardinal.assembly_card
#print axioms ZF.TypeCardinal.read_construction
#print axioms Direct.Realization.proposition_8_7
#print axioms Direct.ttt_exact_cardinality
#print axioms Direct.rank_exact_cardinality
#print axioms ZF.TypeCardinal.agreement
