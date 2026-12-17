import Lean
open Lean

def requireIn (reached : NameSet) (required excluded : List Name) : IO Unit := do
  for n in required do
    unless reached.contains n do throw <| IO.userError s!"missing {n}"
  for n in excluded do
    if reached.contains n then throw <| IO.userError s!"unexpected {n}"

/-- Traverse the actual imported constants. This intentionally bypasses
the cache used by the axiom-printing command. -/
partial def closure (env : Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | throw <| IO.userError s!"Unresolved reference {n}"
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
  if let .axiomInfo _ := c then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"Unapproved axiom {n}"
  for child in c.getUsedConstantsAsSet do closure env child

def traceProof (env : Environment) (seen : NameSet) (n : Name) (yes no : List Name) : IO Unit := do
  let (_, visited) ← (closure env n).run {}
  let localDeps := visited.toList.filter fun d => seen.contains d
  requireIn visited (yes ++ [`Classical.choice, `propext, `Quot.sound]) no
  IO.println s!"PASS {n} | {localDeps.length} local dependencies including root | required {yes} | excluded {no}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Direct}] {} (trustLevel := 0)
  let mut names : NameSet := {}
  let mut total := 0
  let mut rep := 0
  for mod in env.header.moduleNames, d in env.header.moduleData do
    unless Name.isPrefixOf `Direct mod do continue
    for ci in d.constants do
      if ci.isUnsafe || ci.isPartial then continue
      total := total + 1
      let some canonical := env.find? ci.name | throw <| IO.userError s!"absent {ci.name}"
      unless ci.type == canonical.type && ci.levelParams == canonical.levelParams do
        throw <| IO.userError s!"conflicting type at {ci.name}"
      unless ci.value? == canonical.value? do
        throw <| IO.userError s!"conflicting proof body at {ci.name}"
      if names.contains ci.name then
        rep := rep + 1
        IO.println s!"same type and proof {ci.name} in {mod}"
      names := names.insert ci.name
  IO.println s!"PASS {total} entries, {rep} duplicate occurrences, {names.toList.length} distinct"
  let (_, allUsed) ← (names.toList.forM (closure env)).run {}
  IO.println s!"PASS full axiom scan of local declaration roots. {allUsed.toList.length} visited."
  let graph := [`Direct.realRays,`Direct.Rays.tangled,`Direct.Rays.matchRanks,`Direct.Locality.conjugate,
    `Direct.Coding.exact_stabilizer,`Direct.Rays.bridge,`Direct.Atlas.windows,`Direct.Windows.ttt]
  let model := [`Direct.ttt_exists]
  let reduction := [`Direct.shift_model,`Direct.Ramsey.finite_ambiguity,`Direct.Compact.ambiguity,
    `Direct.saturatedModel,`Direct.countable_hull,`Direct.BackForth.isomorphism,`Direct.erase_types]
  let cylinder := [`Direct.nf_of_ttt,`Direct.Collapse.truth,`Direct.Fubini.move]
  let syntactic := [`Direct.DB.Derives.sound,`Direct.NF.deBruijn]
  let forbidden := [`Direct.NF,`Direct.DB.Model,`Direct.DB.Derives,`Direct.nf_consistent,
    `Direct.nf_exists,`Direct.ramsey_nf,`Direct.end_to_end,`Direct.nat_nf]
  traceProof env names `Direct.ttt_exists graph (reduction ++ cylinder ++ forbidden)
  traceProof env names `Direct.ttt4_eight (graph ++ model ++ [`Direct.ttt4_exists, `Direct.TTT.restrict]) (reduction ++ cylinder ++ forbidden)
  traceProof env names `Direct.ttt_ordered (graph ++ model ++ [`Direct.Ordered.restrict, `Direct.Compact.ttt]) (reduction ++ cylinder ++ forbidden)
  traceProof env names `Direct.end_to_end (graph ++ reduction ++ syntactic ++ [`Direct.nat_models, `Direct.TTT.restrict]) cylinder
  traceProof env names `Direct.nf_consistent (graph ++ model ++ cylinder ++ syntactic) reduction
  traceProof env names `Direct.ramsey_consistent (graph ++ reduction ++ syntactic) cylinder
  traceProof env names `Direct.DB.Derives.sound [`Direct.DB.Formula.holds_compAxiom,`Direct.DB.Formula.holds_extAxiom] (graph ++ model ++ cylinder ++ reduction)
