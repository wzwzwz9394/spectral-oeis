import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/- Adapted from Alex Berish, Azerite Labs (2026), Apache-2.0.
   https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/external/Replay.lean
   Set the root to the A373867 theorem and validate its actual dependency cone.
   This program is standalone verification code. No proof imports it. -/
open Lean

def rootName := `OMA.S_oeis_a373867.main
def closure (env : Environment) (out : IO.FS.Handle) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let cachedNames := env.header.moduleNames
  let mut todo := [rootName]
  let mut ax : NameSet := {}
  let mut edges := 0
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some ci := env.constants.find? n | throw <| IO.userError s!"Missing {n}"
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"No source for {n}"
    let file := cachedNames[i.toNat]!
    out.putStrLn s!"{n}\t{file}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial {n}"
    match ci with
    | .axiomInfo _ =>
      unless allowed.contains n do throw <| IO.userError s!"Unexpected axiom {n}"
      ax := ax.insert n
    | .inductInfo i => todo := i.all ++ todo
    | _ => pure ()
    seen := seen.insert n ci
    for ref in ci.getUsedConstantsAsSet do
      edges := edges + 1
      if !seen.contains ref then todo := ref :: todo
  unless allowed.all (fun n => ax.contains n) do
    throw <| IO.userError s!"Unexpected axioms {ax.toList}"
  IO.println s!"Axioms {ax.toList}"
  IO.println s!"Visited {seen.size} declarations and {edges} references, no unsafe or partial constants"
  return seen

def main (args : List String) : IO Unit := do
  let [dest, mode] := args | throw <| IO.userError "Expected destination followed by inspect or replay"
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := `A373867}] {} (trustLevel := 0)
  let some (.thmInfo original) := env.constants.find? rootName
    | throw <| IO.userError "Root missing or not a theorem"
  let graph ← IO.FS.withFile dest .write (closure env)
  let cachedNames := env.header.moduleNames
  let mut upstream : NameSet := {}
  let mut localFiles : NameSet := {}
  for (n, _) in graph do
    if let some i := env.getModuleIdxFor? n then
      let file := cachedNames[i.toNat]!
      if (`OAI).isPrefixOf file then upstream := upstream.insert file
      if (`A373867).isPrefixOf file then localFiles := localFiles.insert file
  IO.println s!"Dependency modules {upstream.toList.length} OAI and {localFiles.toList.length} A373867"
  for n in [`OAI.NumberTheory.Beal.Spectral.inequality, `OMA.S_oeis_a373867.viaSpectral,
      `Leyland.pair_at_prime, `Leyland.height_nat, `Leyland.Verify.all_rows,
      `Leyland.Verify.rejects_sound, `Leyland.Verify.through1151] do
    unless graph.contains n do throw <| IO.userError s!"Missing expected dependency {n}"
    IO.println s!"Reachable {n}"
  if mode == "inspect" then return
  unless mode == "replay" do throw <| IO.userError s!"Bad mode {mode}"
  IO.println s!"Replaying {graph.size} declarations into an empty kernel environment"
  let checked ← (← mkEmptyEnvironment).toKernelEnv.replay graph
  let some (.thmInfo fresh) := checked.constants.find? rootName
    | throw <| IO.userError "Replayed theorem missing"
  unless fresh.type == original.type && fresh.value == original.value do
    throw <| IO.userError "The theorem type or proof did not survive replay"
  IO.println s!"Verified the same type and proof term for {rootName}"
  IO.println s!"Kernel replay passed {rootName}"
