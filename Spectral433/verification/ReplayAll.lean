import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/- Adapted from Alex Berish, Azerite Labs (2026), Apache-2.0.
   https://github.com/alex-berish/maths/blob/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan/external/Replay.lean
   Lean 4.33.1 adaptation. Check each dependency graph and replay each in isolation.
   This program is standalone verification code. No proof imports it. -/
open Lean


def closure (rootName : Name) (env : Environment) (out : IO.FS.Handle) :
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
  let [dest, mode, requested] := args | throw <| IO.userError "Expected directory, inspect or replay, and case"
  initSearchPath (← findSysroot)
  let cases := [(`OMA.S_oeis_a068869.main, "A068869"), (`OMA.S_oeis_a247838.main, "A247838"),
    (`OMA.S_oeis_a373867.main, "A373867")]
  let cases := cases.filter fun x => x.2 == requested
  unless cases.length == 1 do throw <| IO.userError "Unknown case"
  let env ← Lean.importModules #[{module := Name.mkSimple requested}] {} (trustLevel := 0)
  let mut shared : Std.HashMap Name ConstantInfo := {}
  for (root, code) in cases do
    IO.println s!"Checking {root}"
    let trace := System.FilePath.mk dest / s!"{code}.tsv"
    let graph ← IO.FS.withFile trace .write (closure root env)
    unless graph.contains `OAI.NumberTheory.Beal.Spectral.inequality do
      throw <| IO.userError "Missing proved spectral inequality"
    for (n,ci) in graph do
      shared := shared.insert n ci
  IO.println s!"Replay graph contains {shared.size} declarations"
  if mode == "inspect" then return
  unless mode == "replay" do throw <| IO.userError s!"Bad mode {mode}"
  let checked ← (← mkEmptyEnvironment).replay shared
  for (root, _) in cases do
    let some (.thmInfo original) := env.constants.find? root
      | throw <| IO.userError s!"Original theorem missing {root}"
    let some (.thmInfo fresh) := checked.constants.find? root
      | throw <| IO.userError s!"Replayed theorem missing {root}"
    unless fresh.type == original.type && fresh.value == original.value do
      throw <| IO.userError s!"Mismatch in the type or proof of {root}"
    IO.println s!"Kernel replay passed {root}"
