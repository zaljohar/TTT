import Lean
open Lean

/-! Reconstruct the dependency graph from declarations loaded at trust level
zero. This is an audit utility only. The proof library does not import it. -/

partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Unexpected unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unexpected axiom {n}"
  for d in c.getUsedConstantsAsSet do visit env d

def inspectProof (env : Environment) (root : Name) (required : List Name := [])
    (external : Bool := false) (calibration : Bool := false) : IO Unit := do
  let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"Not a theorem {root}"
  let (_, seen) ← (visit env root).run {}
  for n in required do
    unless seen.contains n do throw <| IO.userError s!"{root} lacks {n}"
  let mut axioms := #[]
  let mut zf := 0
  let mut direct := 0
  for n in seen do
    if let some (.axiomInfo _) := env.find? n then axioms := axioms.push n
    if Name.isPrefixOf `ZF n then zf := zf + 1
    if Name.isPrefixOf `ZF.BethCardinal n || Name.isPrefixOf `ZF.BethCalibration n ||
        Name.isPrefixOf `ZFSet n then
      unless calibration do throw <| IO.userError s!"Unexpected external calibration dependency in {root}: {n}"
    if Name.isPrefixOf `Direct n then
      direct := direct + 1
      unless external do throw <| IO.userError s!"{root} unexpectedly uses {n}"
  IO.println s!"PASS {root} | ZF {zf} | Direct {direct} | axioms {axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ZF}] {} (trustLevel := 0)
  IO.println "Checking named proofs for unexpected axioms, unsafe definitions, partial definitions and Direct dependencies."
  inspectProof env `ZF.Code.Route.conditional [`ZF.pure_iff, `ZF.complete, `ZF.sound,
    `ZF.Ray.laws, `ZF.Tower.commonRanks, `ZF.Code.Ranks.iso, `ZF.Code.finite_charts,
    `ZF.Code.Support.requirement, `ZF.Code.eraseInternal, `ZF.Code.model_consistency]
  inspectProof env `ZF.Code.Route.conditional_traces [`ZF.Code.Finite.trace_iff]
  inspectProof env `ZF.Code.Route.conditional_bounds [`ZF.Code.Finite.uniform_iff]
  for n in [`ZF.Code.Route.finite_conditional, `ZF.Code.pure_least, `ZF.Code.pure_trace_equivalence,
      `ZF.Code.pure_truth, `ZF.Code.pure_typed_evaluation, `ZF.Code.pure_witnesses_to_consistency,
      `ZF.Code.pure_chains_to_tangled, `ZF.Code.pure_shifted_tangled_consistency,
      `ZF.Code.pure_links_to_no_refutation, `ZF.Code.Ranks.pure_correspondence,
      `ZF.Code.Finite.pure_all_bounds_equivalence, `ZF.Code.Finite.specialization,
      `ZF.Ray.pure_graph_laws, `ZF.Tower.pure_graph_common, `ZF.Orbit.pure_rank_matching,
      `ZF.Orbit.pure_multiplicities, `ZF.Orbit.pure_lifts, `ZF.Ultra.pure_free,
      `ZF.Ramsey.pure_modulo, `ZF.Product.pure_full] do
    inspectProof env n
  IO.println "The discharged premises, both consistency routes and the bound."
  inspectProof env `ZF.Code.Route.pure_assembly [`ZF.Estimate.pure_estimates,
    `ZF.Orbit.step_upper, `ZF.Estimate.orbit_bound, `ZF.Stab.beth_lower, `ZF.Stab.multiplicities,
    `ZF.Estimate.gaps, `ZF.Ray.translate, `ZF.Restore.Context.network, `ZF.Restore.realize]
  inspectProof env `ZF.Code.Route.pure_transfer [`ZF.Cyl.typed_shift, `ZF.Cyl.transferLaw,
    `ZF.Cyl.permutation,`ZF.Cyl.streams]
  inspectProof env `ZF.Code.Route.zfc_con_nf [`ZF.Code.Route.pure_assembly, `ZF.Code.Route.pure_transfer,
    `ZF.Code.Route.conditional, `ZF.Code.model_consistency, `ZF.complete, `ZF.pure_iff]
  inspectProof env `ZF.Beth.pure_construction [`ZF.Beth.within_four, `ZF.Beth.Four.strict, `ZF.Beth.cantor,
    `ZF.Beth.smallAssembly, `ZF.Beth.tower, `ZF.Beth.commonRanks, `ZF.Beth.trimChain, `ZF.Beth.streamBound,
    `ZF.Cyl.transferLaw, `ZF.Cyl.permutation, `ZF.Beth.smallModel, `ZF.Beth.database, `ZF.Code.Finite.least,
    `ZF.Estimate.both, `ZF.Restore.assembleFromBounds, `ZF.pure_iff, `ZF.complete]
  inspectProof env `ZF.zfc_proves_con_nf [`ZF.Beth.pure_construction, `ZF.Beth.pure_extract,
    `ZF.Beth.pure_bounded_model, `ZF.Beth.pure_bounded_consistency, `ZF.Code.model_consistency]
  inspectProof env `ZF.end_to_end [`ZF.zfc_proves_con_nf, `ZF.Code.Route.pure_assembly,
    `ZF.Code.Route.pure_transfer, `ZF.Code.Route.zfc_all_bounds, `ZF.Beth.zfc_no_nf_refutation]
  for n in [`ZF.Code.Route.zfc_no_nf_refutation, `ZF.Code.Route.zfc_all_bounds,
      `ZF.Code.Route.finite_zfc_con_nf, `ZF.Code.Route.pure_tangled, `ZF.Code.Route.pure_witnesses,
      `ZF.Beth.finite_zfc_con_nf, `ZF.Beth.zfc_no_nf_refutation, `ZF.Beth.pure_nf_model,
      `ZF.Beth.pure_bounded_model, `ZF.Beth.construction_is_sentence, `ZF.Beth.bounded_is_sentence,
      `ZF.Beth.Four.strict, `ZF.Estimate.both, `ZF.Restore.pure_geometry, `ZF.Cyl.pure_streams] do
    inspectProof env n
  IO.println "External calibration in actual sets. This is excluded from the theorem closures above."
  for n in [`ZF.BethCardinal.four, `ZF.BethCalibration.Realizes.calibration,
      `ZF.BethCalibration.Concrete.example_calibration, `ZF.BethCalibration.Realizes.read_model,
      `ZF.BethCalibration.Realizes.read_construction] do
    inspectProof env n [] false true
  IO.println "Separate adequacy and external results. Direct dependencies are expected here."
  inspectProof env `ZF.Code.Finite.standard_adequacy [`Direct.DB.Derives] true
  inspectProof env `ZF.Code.zfc_each_bound [`Direct.end_to_end, `ZF.Code.Finite.each_bound] true
  inspectProof env `ZF.Code.remaining_iff [`Direct.end_to_end, `ZF.Code.Finite.nonstandard_gap] true
  IO.println "All declarations in the specified proof closures passed."
