import ZF
/-! Exact endpoint tests. No additional declarations or hypotheses in the theory. -/
open ZF ZF.Code ZF.Code.Route
set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

-- What is being tested?
#print ZF.Proves
#print ZF.PureZFC
#print ZF.SetAx.Base
#print ZF.Code.Goal
#print ZF.Code.NFConsistency
#print ZF.Code.ConNF
#print ZF.Code.Finite.NoTrace
#print ZF.Code.Finite.Uniform
#print ZF.Code.Route.Assemble
#print ZF.Code.Route.Transfer
#print ZF.Code.Realizations
#print ZF.Code.EveryChain
#print ZF.Code.LinkWitnesses

-- Preserve the original conditional and check each former premise separately.
example : Proves PureZFC (.imp Assembly (.imp Transfer NFConsistency)) := conditional
example : Proves PureZFC (.imp Assembly (.imp Transfer NoNFRefutation)) := conditional_traces
example : Proves PureZFC (.imp Assembly (.imp Transfer ZF.Code.Finite.AllBounds)) := conditional_bounds
example : Proves PureZFC Assembly → Proves PureZFC Transfer → Proves PureZFC NFConsistency := of_inputs
example : Proves PureZFC (.imp WitnessExistence NFConsistency) := pure_witnesses_to_consistency
example : Proves PureZFC (.imp LinkExistence NoNFRefutation) := pure_links_to_no_refutation
example : Proves PureZFC (.imp FiniteRealization TTTModel) := pure_chains_to_tangled
example : Proves PureZFC (.imp ShiftModel NFConsistency) := pure_shifted_tangled_consistency
example : Proves PureZFC (SetAx.bic NFConsistency NoNFRefutation) := pure_trace_equivalence
example : Proves PureZFC (SetAx.bic NFConsistency ZF.Code.Finite.AllBounds) :=
  ZF.Code.Finite.pure_all_bounds_equivalence
example : PureForm NFConsistency ∧ NFConsistency.Closed := consistency_is_sentence
example : PureForm NoNFRefutation ∧ NoNFRefutation.Closed := no_refutation_is_sentence
example : PureForm ZF.Code.Finite.AllBounds ∧ ZF.Code.Finite.AllBounds.Closed :=
  ZF.Code.Finite.all_bounds_sentence
example : PureForm Assembly ∧ Assembly.Closed := assembly_sentence
example : PureForm Transfer ∧ Transfer.Closed := transfer_sentence

-- Unconditional object-theory results.
example : Proves PureZFC (purify Ray.lawSentence.form) := Ray.pure_graph_laws
example : Proves PureZFC (purify Tower.graphCommonSentence.form) := Tower.pure_graph_common
example : Proves PureZFC (purify Orbit.rankSentence.form) := Orbit.pure_rank_matching
example : Proves PureZFC (purify Orbit.liftsSentence.form) := Orbit.pure_lifts
example : Proves PureZFC (purify Ranks.sentence.form) := Ranks.pure_correspondence
example : Proves PureZFC Ultra.FreeUltrafilter := Ultra.pure_free
example : Proves PureZFC Ramsey.Modulo := Ramsey.pure_modulo
example : Proves PureZFC ZF.Product.FullQuotient := ZF.Product.pure_full

-- Separate metatheorems. The natural number in the first line is external.
example (n : Nat) : Proves PureZFC (purify (ZF.Code.Finite.noShortTrace n)) := zfc_each_bound n
example : Goal ↔ ZF.Code.Finite.NoNonstandardTrace := remaining_iff
example : Goal ↔ Proves PureZFC ZF.Code.Finite.AllBounds := ZF.Code.Finite.goal_iff_all_bounds
example : ¬ Direct.DB.Derives [] .bot := checked_external
#check ZF.sound
#check ZF.complete
#check ZF.pure_iff
#check ZF.Proves.finite_support
#check ZF.Code.Route.conditional
#check ZF.Code.Route.of_inputs
#check ZF.Code.Finite.standard_adequacy
#check ZF.Code.Finite.specialization
#check ZF.Code.zfc_each_bound
#check ZF.Code.obstruction
#print axioms ZF.Code.Route.conditional
#print axioms ZF.Code.Route.conditional_traces
#print axioms ZF.Code.Route.conditional_bounds
#print axioms ZF.Code.Finite.pure_all_bounds_equivalence
#print axioms ZF.Code.pure_witnesses_to_consistency
#print axioms ZF.Code.pure_chains_to_tangled
#print axioms ZF.Ray.pure_graph_laws
#print axioms ZF.Tower.pure_graph_common
#print axioms ZF.Orbit.pure_rank_matching
#print axioms ZF.Orbit.pure_lifts
#print axioms ZF.Ramsey.pure_modulo
#print axioms ZF.Product.pure_full
#print axioms ZF.Code.zfc_each_bound
#print axioms ZF.Code.remaining_iff
#print axioms Direct.end_to_end

-- Main results. Each declaration below has no hypotheses.
example : Proves PureZFC Assembly := ZF.Code.Route.pure_assembly
example : Proves PureZFC Transfer := ZF.Code.Route.pure_transfer
example : Proves PureZFC TTTModel := ZF.Code.Route.pure_tangled
example : Proves PureZFC NFConsistency := ZF.Code.Route.zfc_con_nf
example : Proves PureZFC NFConsistency := ZF.zfc_proves_con_nf
example : Proves PureZFC NoNFRefutation := ZF.Code.Route.zfc_no_nf_refutation
example : Proves PureZFC NoNFRefutation := ZF.Beth.zfc_no_nf_refutation
example : Proves PureZFC ZF.Code.Finite.AllBounds := ZF.Code.Route.zfc_all_bounds
example : Proves PureZFC Beth.Construction := ZF.Beth.pure_construction
example : Proves PureZFC Beth.BoundedExistence := ZF.Beth.pure_bounded_model
example : Proves PureZFC (purify internalSentence.form) := ZF.Beth.pure_nf_model
example : PureForm Beth.Construction ∧ Beth.Construction.Closed := Beth.construction_is_sentence
example : PureForm Beth.BoundedExistence ∧ Beth.BoundedExistence.Closed := Beth.bounded_is_sentence
example : ∃ A : List Form, (∀ q ∈ A, PureZFC q) ∧ Proves (fun q => q ∈ A) NFConsistency :=
  ZF.Beth.finite_zfc_con_nf
example : Goal := ZF.zfc_proves_con_nf
example : Goal := ZF.Code.Route.of_inputs ZF.Code.Route.pure_assembly ZF.Code.Route.pure_transfer

-- Check the concrete syntactic presentation against the original propositions.
example {M : Type} {s : Str M} (h : Models s) (v : Nat → M) :
    NFConsistency.eval s v ↔ ConNF s :=
  (eval_purify h.defined v conSentence.form).trans (conSentence.correct s v)
example {M : Type} {s : Str M} (h : Models s) (v : Nat → M) :
    Beth.Construction.eval s v ↔ Beth.WithinFour s :=
  (eval_purify h.defined v Beth.constructionSentence.form).trans
    (Beth.constructionSentence.correct s v)
example {M : Type} {s : Str M} (h : Models s) (v : Nat → M) :
    Beth.BoundedExistence.eval s v ↔ Beth.HasHereditaryModel s :=
  (eval_purify h.defined v Beth.hereditarySentence.form).trans (Beth.hereditarySentence.correct s v)

#print ZF.Beth.Four
#print ZF.Beth.Hereditary
#print ZF.Beth.H
#print ZF.Beth.WithinFour
#print ZF.Beth.HasHereditaryModel
#print ZF.Beth.HereditaryModel
#check ZF.end_to_end
#check ZF.zfc_proves_con_nf
#check ZF.Code.Route.pure_assembly
#check ZF.Code.Route.pure_transfer
#check ZF.Code.Route.zfc_all_bounds
#check ZF.Beth.finite_zfc_con_nf
#check ZF.BethCalibration.Realizes.read_construction
#check ZF.BethCalibration.Realizes.read_model
#check ZF.BethCalibration.Concrete.example_calibration
#print axioms ZF.Code.Route.pure_assembly
#print axioms ZF.Code.Route.pure_transfer
#print axioms ZF.Code.Route.pure_tangled
#print axioms ZF.Code.Route.zfc_con_nf
#print axioms ZF.Code.Route.zfc_no_nf_refutation
#print axioms ZF.Code.Route.zfc_all_bounds
#print axioms ZF.Beth.pure_construction
#print axioms ZF.Beth.pure_bounded_model
#print axioms ZF.Beth.pure_nf_model
#print axioms ZF.Beth.zfc_no_nf_refutation
#print axioms ZF.Beth.finite_zfc_con_nf
#print axioms ZF.BethCalibration.Realizes.read_construction
#print axioms ZF.BethCalibration.Realizes.read_model
#print axioms ZF.BethCalibration.Concrete.example_calibration
#print axioms ZF.zfc_proves_con_nf
#print axioms ZF.end_to_end
