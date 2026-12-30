import Lean
import Lean.Replay

/-!
Recheck an explicitly listed family of legacy Lean modules. Import its
external dependencies only. No original declaration in the target batch
may come from an imported module of that batch. replay.py validates the
partition and covers every project dependency recursively.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  if mods.isEmpty then throw (IO.userError "empty batch")
  let mut entries : Array (Name × ModuleData) := #[]
  let mut deps : Array Import := #[]
  for name in mods do
    unless (`Impact).isPrefixOf name do throw (IO.userError s!"bad target {name}")
    let path ← findOLean name
    let (data, _) ← readModuleData path
    if data.isModule then throw (IO.userError s!"new module system {name}")
    for imp in data.imports do
      unless mods.contains imp.module || deps.any (fun i => i.module == imp.module) do
        deps := deps.push imp
    entries := entries.push (name, data)
  let base ← importModules deps {}
  for name in base.header.moduleNames do
    if (`Impact).isPrefixOf name then
      if mods.contains name then throw (IO.userError s!"circular batch {name}")
      IO.println s!"USES {name}"
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut skipped := 0
  for (mod, data) in entries do
    IO.println s!"MODULE {mod} {data.constants.size}"
    for ci in data.constants do
      match ci with
      | .axiomInfo _ => throw (IO.userError s!"project axiom {ci.name}")
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw <| IO.userError s!"skipped theorem {ci.name}"
        skipped := skipped + 1
        IO.println s!"SKIP {ci.name}"
      if let some prev := base.find? ci.name <|> cs[ci.name]? then
        unless prev.type == ci.type && prev.levelParams == ci.levelParams do
          throw (IO.userError s!"different types of {ci.name}")
        IO.println s!"DUP {ci.name}"
      else
        IO.println s!"ADD {ci.name}"
        cs := cs.insert ci.name ci
  IO.println s!"TOTAL {mods.length} {cs.size} {proofs} {skipped}"
  (← IO.getStdout).flush
  let checked ← Environment.replay cs base
  for (name, ci) in cs.toList do
    unless ci.isUnsafe || ci.isPartial do
      unless !(base.contains name) && checked.contains name do
        throw (IO.userError s!"missing {name}")
  IO.println "Replay successful."
