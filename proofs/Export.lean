import Lean
import LeanExport.Basic

open Lean

/--
Exports every constant that the given modules declare, together with all constants they depend on.

`lake check` has no option for this: it always exports everything in scope, which includes all of `Init` and `Std`.
The names cannot be passed to `leanexport` either, because it fails to parse some generated names.
-/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := args.toArray.map String.toName
  let env ← importModules (targets.map ({ module := · })) {}
  let mut names := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains module then
      names := names ++ data.constNames
  IO.eprintln s!"Exporting {names.size} constants of {targets.size} modules and their dependencies"
  LeanExport.dumpEnv env (some names.toList)
