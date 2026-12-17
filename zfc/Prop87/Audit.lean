import Lean

/-!
# Closure checks for the carrier calculation

Import the candidate modules at trust level zero. Scan all their declarations,
including generated and private ones. Check the eleven endpoint dependencies
and the seven semantic proofs independently of the proof export.
-/
open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

partial def visit (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    unless allowed.contains n do
      throw <| IO.userError s!"Unapproved axiom {n}"
  for d in c.getUsedConstantsAsSet do visit env d

def endpoints : List (Name × List Name) := [
  (`ZF.TypeCardinal.proposition_8_7,
    [`ZF.TypeCardinal.palette_card, `ZF.TypeCardinal.slice_card, `ZF.TypeCardinal.carrier_card]),
  (`ZF.TypeCardinal.comparison, [`ZF.TypeCardinal.carrier_card, `Ordinal.omega]),
  (`ZF.TypeCardinal.reads_built,
    [`ZF.Ray.Built, `ZF.TypeCardinal.reads_palette, `ZF.TypeCardinal.reads_slice_graph,
     `ZF.TypeCardinal.reads_vertices]),
  (`ZF.TypeCardinal.graph_cardinalities,
    [`ZF.TypeCardinal.reads_built, `ZF.TypeCardinal.slice_card, `ZF.TypeCardinal.carrier_card]),
  (`ZF.TypeCardinal.concrete_graph,
    [`ZF.TypeCardinal.concrete_built, `ZF.BethCalibration.Concrete.realization,
     `ZF.TypeCardinal.graph_cardinalities]),
  (`ZF.TypeCardinal.assembly_card, [`ZF.Beth.SmallAssembly, `ZF.TypeCardinal.graph_cardinalities]),
  (`ZF.TypeCardinal.read_construction,
    [`ZF.BethCalibration.Realizes.read_construction, `ZF.TypeCardinal.assembly_card]),
  (`Direct.Realization.proposition_8_7,
    [`Direct.Realization.card_palette, `Direct.Realization.card_slice, `Direct.Realization.card_vertices]),
  (`Direct.ttt_exact_cardinality,
    [`Direct.Rays.tangled, `Direct.realRays, `Direct.Realization.card_vertices]),
  (`Direct.rank_exact_cardinality,
    [`Direct.Rays.rankCard, `Direct.Realization.card_vertices]),
  (`ZF.TypeCardinal.agreement,
    [`ZF.TypeCardinal.proposition_8_7, `Direct.Realization.proposition_8_7])]

def audits : List (Name × List Name) := [
  (`ZF.TypeCardinal.Audit.ray_cutoff,
    [`ZF.TypeCardinal.reads_large, `ZF.TypeCardinal.extra_card, `ZF.TypeCardinal.palette_card]),
  (`ZF.TypeCardinal.Audit.point_fields,
    [`ZF.TypeCardinal.points, `ZF.BethCalibration.num_inj, `ZFSet.mem_powerset]),
  (`ZF.TypeCardinal.Audit.slice_growth,
    [`ZF.TypeCardinal.proposition_8_7, `Cardinal.cantor]),
  (`ZF.TypeCardinal.Audit.unique_slice,
    [`ZF.TypeCardinal.reads_built, `ZF.TypeCardinal.graph_cardinalities]),
  (`ZF.TypeCardinal.Audit.concrete_growth,
    [`ZF.TypeCardinal.concrete_graph, `ZF.TypeCardinal.Audit.slice_growth]),
  (`ZF.TypeCardinal.Audit.same_assembly,
    [`ZF.TypeCardinal.read_construction, `ZF.TypeCardinal.comparison, `ZF.BethCardinal.hull]),
  (`ZF.TypeCardinal.Audit.all_types,
    [`Direct.ttt_exact_cardinality, `Direct.rank_exact_cardinality, `ZF.TypeCardinal.agreement,
      `Direct.TTT.comp, `Direct.TTT.ext])]

def checkTheorem (env : Environment) (roots : NameSet) (isEndpoint : Bool)
    (n : Name) (required : List Name) : IO Unit := do
  unless roots.contains n do throw <| IO.userError s!"Missing local theorem {n}"
  let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Expected theorem {n}"
  let (_,deps) ← (visit env n).run {}
  for r in required do
    unless deps.contains r do throw <| IO.userError s!"{n} missing required dependency {r}"
  -- The two counts are proved independently before their comparison.
  if n != `ZF.TypeCardinal.agreement && n != `ZF.TypeCardinal.Audit.all_types then
    let forbidden := if Name.isPrefixOf `Direct n then `ZF else `Direct
    for d in deps do
      if Name.isPrefixOf forbidden d then
        throw <| IO.userError s!"{n} unexpectedly uses {d}"
  let axs := allowed.filter fun a => deps.contains a
  unless axs == allowed do throw <| IO.userError s!"Unexpected axioms for {n}: {axs}"
  let label := if isEndpoint then "endpoint " else ""
  IO.println s!"PASS {label}{n} | visited {deps.toList.length} | axioms {axs}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected directory containing Semantic.olean"
  initSearchPath (← findSysroot)
  searchPathRef.modify (fun p => (System.FilePath.mk dir) :: p)
  let env ← importModules #[{module := `Semantic}] {} (trustLevel := 0)
  let expected := [`Prop87, `Prop87.Sets, `Prop87.Count, `Prop87.Level, `Prop87.ReadGraph,
    `Prop87.Example, `Prop87.Results, `Prop87.Direct, `Semantic]
  let mut seen : NameSet := {}
  let mut roots : NameSet := {}
  let mut semantic : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless Name.isPrefixOf `Prop87 mod || mod == `Semantic do continue
    unless expected.contains mod do throw <| IO.userError s!"Unexpected module {mod}"
    seen := seen.insert mod
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
      -- The compiler generates this implementation for recursive addresses.
      -- It may never be reached from a proof or any other safe declaration.
      if (ci.isUnsafe || ci.isPartial) && ci.name == `ZF.TypeCardinal.address._unsafe_rec &&
          mod == `Prop87.Sets then
        IO.println s!"Excluded generated implementation {ci.name}"
        continue
      if ci.isPartial || ci.isUnsafe then throw <| IO.userError s!"Unexpected unsafe root {ci.name} in {mod} (unsafe={ci.isUnsafe} partial={ci.isPartial})"
      let some c := env.find? ci.name | throw <| IO.userError s!"Absent declaration {ci.name}"
      unless ci.type == c.type && ci.levelParams == c.levelParams &&
          ci.value? true == c.value? true && ci.isUnsafe == c.isUnsafe && ci.isPartial == c.isPartial do
        throw <| IO.userError s!"Conflicting declaration {ci.name} in {mod}"
      if mod == `Semantic then semantic := semantic.insert ci.name
      else roots := roots.insert ci.name
  for m in expected do
    unless seen.contains m do throw <| IO.userError s!"Missing audit input {m}"
  let (_,reached) ← (roots.toList.forM (visit env)).run {}
  let (_,other) ← (semantic.toList.forM (visit env)).run {}
  let fields ← IO.FS.lines "Prop87/targets.txt"
  unless fields.toList == endpoints.map (fun p => p.1.toString) do
    throw <| IO.userError "Endpoint list differs from the export manifest"
  IO.println s!"PASS Prop87 proof roots {roots.toList.length}, {reached.toList.length} visited"
  IO.println s!"PASS semantic roots {semantic.toList.length}, {other.toList.length} visited"
  for (n, required) in endpoints do checkTheorem env roots true n required
  for (n, required) in audits do checkTheorem env semantic false n required
  IO.println "PASS all eleven endpoints and seven semantic checks for Proposition 8.7"
