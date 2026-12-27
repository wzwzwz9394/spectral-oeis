import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Independent verification utility. No proof imports this file.
Adapted from Alex Berish's external/Replay.lean (Apache-2.0) with the trace and
module checks also used by the local A247838 verification utility.
https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/external/Replay.lean
-/
open Lean

def closure (env : Environment) (roots : List Name) (out : IO.FS.Handle) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  let mut axioms : NameSet := {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := env.constants.find? n | throw <| IO.userError s!"Missing {n}"
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No source for {n}"
    let file := env.header.moduleNames[i.toNat]!
    out.putStrLn s!"{n}\t{file}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
      axioms := axioms.insert n
    | .inductInfo i => todo := i.all ++ todo
    | _ => pure ()
    seen := seen.insert n ci
    for ref in ci.getUsedConstantsAsSet do
      if !seen.contains ref then todo := ref :: todo
  unless allowed.all (fun n => axioms.contains n) do
    throw <| IO.userError s!"Unexpected axiom set {axioms.toList}"
  IO.println s!"Axioms {axioms.toList}"
  IO.println s!"Visited {seen.size} declarations, no unsafe or partial constants"
  return seen

def main (args : List String) : IO Unit := do
  let [target, dest, action] := args |
    throw <| IO.userError "Expected full or compact, output filename, inspect or replay"
  let full := target == "full"
  unless full || target == "compact" do throw <| IO.userError "Unknown target"
  let (mod, roots) := if full then (`A068869, [`OMA.S_oeis_a068869.main])
    else (`Compact, [`OMA.S_oeis_a068869.main_of_signed, `OMA.S_oeis_a068869.main_of_pair,
      `OMA.S_oeis_a068869.main_of_separation])
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := mod}] {} (trustLevel := 0)
  let graph ← IO.FS.withFile dest .write (closure env roots)
  let mut upstream : NameSet := {}
  let mut brocard : NameSet := {}
  for (n, _) in graph do
    if let some i := env.getModuleIdxFor? n then
      let file := env.header.moduleNames[i.toNat]!
      if (`OAI).isPrefixOf file then upstream := upstream.insert file
      if (`Brocard).isPrefixOf file then brocard := brocard.insert file
  IO.println s!"Dependency modules {upstream.toList.length} OAI and {brocard.toList.length} Brocard"
  let needed := if full then
    [`OAI.NumberTheory.Beal.Spectral.inequality, `Brocard.FiberCalc.signed_of_global,
      `ShiftFactorial.signed_comparison, `ShiftSieve.finite_no_square]
    else [`ShiftCompact.finite_no_square, `ShiftWeak.obstruction, `ShiftSeparation.factorial_lower]
  for n in [`ShiftFactorial.split, `ShiftFactorial.shifted_pair, `ShiftFactorial.exclude_tail] ++ needed do
    unless graph.contains n do throw <| IO.userError s!"Missing expected dependency {n}"
    IO.println s!"Reachable {n}"
  for n in [`Brocard.pairs, `Brocard.indices, `Erdos398.erdos_398, `sorryAx, `Lean.ofReduceBool] do
    if graph.contains n then throw <| IO.userError s!"Forbidden dependency {n}"
  if action == "inspect" then return
  unless action == "replay" do throw <| IO.userError "Unknown action"
  IO.println s!"Replaying {graph.size} declarations into an empty kernel environment"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay graph
  for n in roots do
    let some (.thmInfo _) := checked.find? n | throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Kernel replay passed {n}"
