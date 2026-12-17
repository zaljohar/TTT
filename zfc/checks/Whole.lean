import Lean

/-!
Scan safe declarations by source module, including private and generated
declarations. Traverse actual type and value references at trust level zero
instead of trusting the text output of the axiom printer.
-/
open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

partial def visitWhole (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
  if c.isUnsafe || c.isPartial then
    throw <| IO.userError s!"Reachable unsafe or partial dependency {n}"
  if let .axiomInfo _ := c then
    unless allowed.contains n do
      throw <| IO.userError s!"Unapproved axiom {n}"
  for d in c.getUsedConstantsAsSet do visitWhole env d

def audits : List (Name × List Name) := [
  (`ZF.SemanticAudit.axiom_inventory, [`ZF.PureZFC, `ZF.SetAx.Base]),
  (`ZF.SemanticAudit.membership_only, [`ZF.Erase.pure_eval, `ZF.PureModels.transfer]),
  (`ZF.SemanticAudit.simultaneous_blocks, [`ZF.Code.Route.pure_assembly, `ZF.Code.Route.assemble_chains]),
  (`ZF.SemanticAudit.shift_on_pairs, [`ZF.Code.Route.pure_transfer, `ZF.Code.Route.pure_tangled]),
  (`ZF.SemanticAudit.bounded_data, [`ZF.Beth.pure_construction, `ZF.Beth.Four.strict]),
  (`ZF.SemanticAudit.total_safe_levels, [`ZF.zfc_proves_con_nf, `ZF.Code.Finite.uniform_iff, `ZF.Stage.uniqueValue]),
  (`ZF.SemanticAudit.finite_refutation_transfer, [`ZF.Code.Route.zfc_all_bounds, `ZF.Code.ConNF.external,
    `Direct.DB.Derives, `ZF.Proves.finite_support])]

def inspectAudit (env : Environment) (localNames : NameSet) (n : Name) (required : List Name) : IO Unit := do
  unless localNames.contains n do throw <| IO.userError s!"Missing semantic audit {n}"
  let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"Expected theorem {n}"
  let (_,deps) ← (visitWhole env n).run {}
  for r in required do
    unless deps.contains r do throw <| IO.userError s!"{n} missing required dependency {r}"
  for d in deps do
    if Name.isPrefixOf `Direct d &&
        !(n == `ZF.SemanticAudit.finite_refutation_transfer && Name.isPrefixOf `Direct.DB d) then
      throw <| IO.userError s!"{n} unexpectedly uses {d}"
  let axs := allowed.filter fun a => deps.contains a
  let expected := if n == `ZF.SemanticAudit.axiom_inventory then [`propext] else allowed
  unless axs == expected do throw <| IO.userError s!"Unexpected axioms for {n}: {axs}"
  IO.println s!"PASS {n} | visited {deps.toList.length} | axioms {axs}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected path containing Semantic.olean"
  initSearchPath (← findSysroot)
  searchPathRef.modify (fun p => (System.FilePath.mk dir) :: p)
  let env ← importModules #[{module := `ZF}, {module := `Semantic}] {} (trustLevel := 0)
  let mut sources : NameSet := {}
  for p in ← (System.FilePath.mk "ZF").walkDir do
    if p.extension == some "lean" then
      let some stem := p.fileStem | throw <| IO.userError s!"Missing file stem {p}"
      sources := sources.insert (.str `ZF stem)
  if sources.toList.isEmpty then throw <| IO.userError "Missing ZF sources"
  let mut mods : NameSet := {}
  let mut names : NameSet := {}
  let mut semantic : NameSet := {}
  let mut total := 0
  let mut unsafeCount := 0
  let mut partialCount := 0
  let mut thms := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless Name.isPrefixOf `ZF mod || mod == `Semantic do continue
    if mod != `Semantic then mods := mods.insert mod
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        unless mod != `Semantic && ((ci.isUnsafe && ci.name.toString.endsWith ".ctorIdx._impl") ||
            (ci.isPartial && ci.name.toString.endsWith "._unsafe_rec")) do
          throw <| IO.userError s!"Unexpected unsafe or partial root {ci.name}"
        if ci.isUnsafe then unsafeCount := unsafeCount + 1 else partialCount := partialCount + 1
        IO.println s!"Excluded {mod} {ci.name} unsafe={ci.isUnsafe} partial={ci.isPartial}"
        continue
      let some c := env.find? ci.name | throw <| IO.userError s!"absent {ci.name}"
      unless ci.type == c.type && ci.levelParams == c.levelParams &&
          ci.value? true == c.value? true && ci.isUnsafe == c.isUnsafe && ci.isPartial == c.isPartial do
        throw <| IO.userError s!"conflicting declaration {ci.name} in {mod}"
      if mod == `Semantic then
        semantic := semantic.insert ci.name
      else
        total := total + 1
        if let .thmInfo _ := ci then thms := thms + 1
        names := names.insert ci.name
  unless mods.contains `ZF do throw <| IO.userError "Missing ZF umbrella"
  for mod in sources do
    unless mods.contains mod do throw <| IO.userError s!"Missing source module {mod}"
  for mod in mods do
    unless mod == `ZF || sources.contains mod do throw <| IO.userError s!"Missing source for {mod}"
  let count := names.toList.length
  IO.println s!"PASS {sources.toList.length} ZF source modules plus umbrella ZF"
  IO.println s!"ZF safe roots {total} occurrences, {thms} theorem occurrences, {total-count} duplicates, {count} distinct"
  IO.println s!"Excluded unsafe {unsafeCount}, partial {partialCount}"
  let (_,reached) ← (names.toList.forM (visitWhole env)).run {}
  let axs := allowed.filter fun a => reached.contains a
  unless axs == allowed do throw <| IO.userError s!"Unexpected ZF axioms {axs}"
  IO.println s!"PASS ZF visited {reached.toList.length}, axioms {axs}"
  let (_, allSemantic) ← (semantic.toList.forM (visitWhole env)).run {}
  IO.println s!"PASS Semantic module {semantic.toList.length} safe roots, {allSemantic.toList.length} visited"
  for (n, required) in audits do inspectAudit env semantic n required
  IO.println "PASS all seven semantic theorem guards"
