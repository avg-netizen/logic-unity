import LogicUnity.CrossRepo.CapClosure

/-! Constant-level dependency cone of the two IV-6 closure theorems.
Traverses every constant reachable from the roots (types and values, as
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
     `LogicUnity.CrossRepo.iv6_all_levels_eq_unbounded]
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let (_, seen) := (roots.forM (coneVisit env)).run {}
  let mods := env.header.moduleNames
  let mut count : Std.HashMap Name Nat := {}
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      count := count.insert m (count.getD m 0 + 1)
    | none => pure ()
  let sorted := count.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let unity := sorted.filter (fun p => p.1.getRoot == `LogicUnity)
  let proofs := sorted.filter (fun p => p.1.getRoot != `LogicUnity &&
    !(p.1.getRoot ∈ [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
      `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]))
  logInfo m!"CONSTANTS {seen.size}"
  logInfo m!"UNITY_MODULES {unity.size}"
  for (m, k) in unity do logInfo m!"U {m} {k}"
  logInfo m!"OTHER_NONLIB_MODULES {proofs.size}"
  for (m, k) in proofs do logInfo m!"P {m} {k}"
  let total := mods.filter (fun m => m.getRoot == `LogicUnity)
  logInfo m!"UNITY_IMPORTED_TOTAL {total.size}"
