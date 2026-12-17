module
import all LeanExport.Basic
import LeanExport.Parse

open Lean LeanExport

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- Reparse the actual NDJSON file using the official reader. Compare every
    exported type and ordinary value (including thm/opaque bodies) with its
    environment counterpart modulo the exporter's annotations and let flags.
    Also check that every safe nonpartial local constant occurs in the file. -/
public def main (args : List String) : IO Unit := do
  let file :: tgt :: mods := args | throw <| IO.userError "Need an export, targets file and one or more modules."
  if mods.isEmpty then throw <| IO.userError "Pass one or more Direct modules."
  initSearchPath (← findSysroot)
  let imports := mods.toArray.map fun mod =>
    { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let data ← IO.FS.withFile file .read fun h => parseStream (IO.FS.Stream.ofHandle h)
  let mut modules := 0
  let mut roots := 0
  let mut names : NameHashSet := {}
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    unless Name.isPrefixOf `Direct modName do continue
    modules := modules + 1
    for ci in modData.constants do
      if ci.isUnsafe || ci.isPartial then continue
      unless data.constMap.contains ci.name do
        throw <| IO.userError s!"Missing local declaration {ci.name}"
      roots := roots + 1
      names := names.insert ci.name
  if roots == 0 then throw <| IO.userError "No local declarations."
  IO.println s!"Covered {roots} safe local declaration occurrences, {names.size} distinct names, {modules} modules."
  let mut found : NameHashSet := {}
  for line in (← IO.FS.lines tgt) do
    if line.isEmpty then continue
    let some n := Syntax.decodeNameLit ("`" ++ line)
      | throw <| IO.userError s!"Invalid target name {line}"
    unless names.contains n && !found.contains n do
      throw <| IO.userError s!"Missing or duplicate target {n}"
    let .thmInfo _ := data.constMap[n]!
      | throw <| IO.userError s!"Target is not a theorem {n}"
    found := found.insert n
    IO.println s!"THEOREM {n}"
  if mods == ["Direct"] && found.size != 27 then
    throw <| IO.userError "Expected 27 distinct target theorems."
  IO.println s!"Matched {found.size} distinct target theorems."
  M.run env do
    let mut bodies := 0
    let mut axioms := 0
    for n in data.constOrder do
      let some orig := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
      let info := data.constMap[n]!
      if (Name.isPrefixOf `Direct n || Name.isPrefixOf `_private.Direct n) && !names.contains n then
        throw <| IO.userError s!"Unexpected local name {n}"
      if info.isUnsafe || info.isPartial || orig.isUnsafe || orig.isPartial then
        throw <| IO.userError s!"Unexpected unsafe or partial declaration {n}"
      if info.isAxiom then
        unless [`propext, `Classical.choice, `Quot.sound].contains n do
          throw <| IO.userError s!"Unexpected axiom {n}"
        axioms := axioms + 1
        IO.println s!"AXIOM {n}"
      modify fun st => { st with noMDataExprs := {} }
      unless kind orig == kind info && orig.levelParams == info.levelParams &&
          (← removeMData orig.type) == info.type do
        throw <| IO.userError s!"Declaration header mismatch at {n}"
      let value ← (orig.value? true).mapM removeMData
      unless value == info.value? true do
        throw <| IO.userError s!"Value mismatch at {n}"
      if value.isSome then bodies := bodies + 1
      if let .recInfo r := orig then
        let .recInfo r' := info | throw <| IO.userError s!"Recursor tag mismatch {n}"
        unless r.rules.length == r'.rules.length do
          throw <| IO.userError s!"Recursor rules length mismatch {n}"
        for a in r.rules, b in r'.rules do
          unless a.ctor == b.ctor && a.nfields == b.nfields && (← removeMData a.rhs) == b.rhs do
            throw <| IO.userError s!"Recursor rule mismatch {n}"
    if mods == ["Direct"] && axioms != 3 then
      throw <| IO.userError "Expected precisely three standard axioms."
    IO.println s!"Matched {data.constOrder.size} types and {bodies} bodies, {axioms} axioms."
