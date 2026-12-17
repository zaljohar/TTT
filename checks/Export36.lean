import LeanExport.Basic

open Lean LeanExport

/-- Select safe declarations by owning module, including internal names.
    Serialization and transitive dependency collection use the stock Lean exporter. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Pass one or more Direct modules."
  initSearchPath (← findSysroot)
  let imports := args.toArray.map fun mod =>
    { module := Syntax.decodeNameLit ("`" ++ mod) |>.get! }
  let env ← importModules imports {}
  let mut roots := #[]
  for modName in env.header.moduleNames, modData in env.header.moduleData do
    unless Name.isPrefixOf `Direct modName do continue
    IO.eprintln s!"MODULE {modName}"
    for ci in modData.constants do
      if ci.isUnsafe || ci.isPartial then continue
      roots := roots.push ci.name
      IO.eprintln s!"LOCAL {ci.name}"
  if roots.isEmpty then throw <| IO.userError "No local declarations found."
  IO.eprintln s!"SAFE_LOCAL_COUNT={roots.size}"
  -- Include every Lake Comparator primitive root, even when the proof does not use it.
  let prims : List Name := [
    `Quot,`Quot.mk,`Quot.lift,`Quot.ind,`propext,`Classical.choice,`Quot.sound,
    `Nat.add,`Nat.sub,`Nat.mul,`Nat.pow,`Nat.gcd,`Nat.div,`Nat.mod,`Nat.beq,`Nat.ble,
    `Nat.land,`Nat.lor,`Nat.xor,`Nat.shiftLeft,`Nat.shiftRight,`String.ofList,`Char.ofNat,
    `List,`eagerReduce,`Nat,`String,`String.mk,`Char,`optParam,`autoParam,`semiOutParam,`outParam]
  dumpEnv env (some (prims ++ roots.toList))
