import Proofs.Dec12.IV6Closure

/-! Constant-level dependency cone of the two ported IV-6 closure theorems,
measured in Lineages on the ported copy (the Unity oleans of CapClosure do
not exist, so the same traversal could not be run in Unity). Traverses
every constant reachable from the roots (types and values, as
`#print axioms` does) and reports the modules owning at least one. -/
open Lean Elab Command

partial def coneVisit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  match env.find? n with
  | none => return
  | some ci =>
    let mut deps : NameSet := ci.type.getUsedConstantsAsSet
    match ci with
    | .defnInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .thmInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .opaqueInfo v => deps := deps.union v.value.getUsedConstantsAsSet
    | .inductInfo v => for c in v.ctors do deps := deps.insert c
    | .ctorInfo v => deps := deps.insert v.induct
    | .recInfo v => for c in v.all do deps := deps.insert c
    | _ => pure ()
    for d in deps do coneVisit env d

run_cmd do
  let env ← getEnv
  let roots : List Name :=
    [`LogicUnity.CrossRepo.iv6_level_limit_closed,
     `LogicUnity.CrossRepo.iv6_all_levels_eq_unbounded,
     `Proofs.N61.iv6_level_limit_closed,
     `Proofs.N61.iv6_all_levels_eq_unbounded]
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let (_, seen) := (roots.forM (coneVisit env)).run {}
  let mods := env.header.moduleNames
  let mut count : Std.HashMap Name Nat := {}
  let mut unityNames : Array (Name × Name) := #[]
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      count := count.insert m (count.getD m 0 + 1)
      if c.getRoot == `LogicUnity || (`_private).isPrefixOf c && (c.toString.splitOn "LogicUnity").length > 1 then
        unityNames := unityNames.push (c, m)
    | none => pure ()
  let libs : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
      `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]
  let sorted := count.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let ported := sorted.filter (fun p => (`Proofs.Dec12).isPrefixOf p.1)
  let lineages := sorted.filter (fun p => !(`Proofs.Dec12).isPrefixOf p.1 && !(p.1.getRoot ∈ libs))
  logInfo m!"CONSTANTS {seen.size}"
  logInfo m!"PORTED_MODULES_OWNING_A_USED_CONSTANT {ported.size}"
  for (m, k) in ported do logInfo m!"U {m} {k}"
  logInfo m!"LINEAGES_MODULES_OWNING_A_USED_CONSTANT {lineages.size}"
  for (m, k) in lineages do logInfo m!"P {m} {k}"
  logInfo m!"UNITY_NAMED_CONSTANTS {unityNames.size}"
  for (c, m) in unityNames.qsort (fun a b => a.1.toString < b.1.toString) do
    logInfo m!"C {c} @ {m}"
  let allPorted := mods.filter (fun m => (`Proofs.Dec12.IV6).isPrefixOf m)
  logInfo m!"IMPORTED_Dec12_IV6_MODULES {allPorted}"
