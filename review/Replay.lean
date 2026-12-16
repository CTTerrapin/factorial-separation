module

public import Lean.CoreM
public import Lean.Replay
public import Lean.Util.FoldConsts

@[expose] public section

/- Adapted from Alex Berish, external/Replay.lean (Apache-2.0).
   This standalone reviewer is never imported by the proof.
   It rejects additional axioms, unsafe declarations and partial declarations.
   By default it replays both proofs and the two aliases. With --inspect it stops
   after dependency inspection so leanchecker can perform the replay on exported data. -/
open Lean

def closure (env : Environment) (roots : List Name) : IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := env.constants.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial: {n}"
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Permitted axiom: {n}"
    | .inductInfo i => todo := i.all ++ todo
    | _ => pure ()
    seen := seen.insert n ci
    for ref in ci.getUsedConstantsAsSet do
      if !seen.contains ref then todo := ref :: todo
  return seen


def target : Name := `Arxiv.«2610.25661».factorial_separation

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let inspectOnly := args == ["--inspect"]
  let (mod, roots) := match (if inspectOnly then [] else args) with
    | [] => (`RegistrySolution, [target, `Separation.brocard_pairs,
        `FactorialSeparation.separation, `FactorialSeparation.brocard_pairs])
    | x :: xs => (x.toName, xs.map String.toName)
  if roots.isEmpty then throw <| IO.userError "Expected a theorem name"
  let env ← Lean.importModules #[{module := mod}] {}
  let graph ← closure env roots
  let mut upstream : NameSet := {}
  let mut other : NameSet := {}
  for (n, _) in graph do
    if let some i := env.getModuleIdxFor? n then
      let file := env.header.moduleNames[i.toNat]!
      if (`OAI).isPrefixOf file then upstream := upstream.insert file
      if (`Brocard).isPrefixOf file then other := other.insert file
  IO.println s!"Dependency modules: {upstream.toList.length} OAI, {other.toList.length} Brocard"
  if roots.contains target then
    for n in [`OAI.NumberTheory.Beal.Spectral.inequality, `Separation.signed_height,
        `Separation.of_height, `Separation.square_small, `Separation.cube_large,
        `Separation.cube_prime_small, `Separation.cube_power_small,
        `Separation.power_small, `Separation.prime_small, `Separation.power_large,
        `Separation.square_large, `Separation.shift_form] do
      unless graph.contains n do throw <| IO.userError s!"Missing proof ingredient: {n}"
      IO.println s!"Reachable: {n}"
    let mut windows := 0
    for i in [:96] do
      let name := Name.str `Separation.SquareCheck s!"part{i}"
      unless graph.contains name do throw <| IO.userError s!"Missing square window: {name}"
      windows := windows + 1
    IO.println s!"Reachable square windows: {windows}"
  if inspectOnly then
    IO.println s!"Reachable declarations: {graph.size}"
    return
  IO.println s!"Replaying {graph.size} declarations into an empty kernel environment"
  (← IO.getStdout).flush
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay graph
  for n in roots do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Kernel replay passed: {n}"
