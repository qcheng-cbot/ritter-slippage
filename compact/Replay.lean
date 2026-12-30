import Lean
import Lean.Replay

/-!
Read the 12 local modules directly and load the shared mathlib environment
only once. Reject project axioms, uncovered proof names or missing sections.
The second pass uses the same kernel as the initial Lean build.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mods : List Name := [`Slippage.Model, `Slippage.Projection, `Slippage.Descent,
    `Slippage.Scores, `Slippage.Series, `Slippage.Trade, `Slippage.Exact,
    `Slippage.Inverse, `Slippage.Cubics, `Slippage.Signs, `Slippage.Upper, `Slippage]
  if mods.isEmpty then throw (IO.userError "empty batch")
  let mut entries : Array (Name × ModuleData) := #[]
  let mut deps : Array Import := #[]
  for name in mods do
    unless (`Slippage).isPrefixOf name do throw (IO.userError s!"bad target {name}")
    let path ← findOLean name
    let (data, _) ← readModuleData path
    if data.isModule then throw (IO.userError s!"new module system {name}")
    for imp in data.imports do
      unless mods.contains imp.module || deps.any (fun i => i.module == imp.module) do
        deps := deps.push imp
    entries := entries.push (name, data)
  let base ← importModules deps {}
  for name in base.header.moduleNames do
    if (`Slippage).isPrefixOf name then
      throw (IO.userError s!"unexpected project dependency {name}")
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
        cs := cs.insert ci.name ci
  IO.println s!"TOTAL {mods.length} {cs.size} {proofs} {skipped}"
  (← IO.getStdout).flush
  let checked ← Environment.replay cs base
  for (name, ci) in cs.toList do
    unless ci.isUnsafe || ci.isPartial do
      unless !(base.contains name) && checked.contains name do
        throw (IO.userError s!"missing {name}")
  let required : List Name := [`slippage_criterion,`slippage_error,`slippage_nonnegative,
    `slippage_positive,`slippage_interval,`Impact.Ritter.unequal,`Impact.Ritter.xi,
    `Impact.Ritter.strict_at_cut,`Impact.Ritter.nonattainment,`Impact.Ritter.improve,
    `Impact.Series.exact_series,`Impact.Light.unbalanced,`Impact.Light.all_tables]
  for n in required do
    unless cs.contains n && checked.contains n do
      throw <| IO.userError s!"missing replay of {n}"
  IO.println "Replay successful."
