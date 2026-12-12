import Proofs.Dec12.IV6Core
import Proofs.Dec12.II6Segment

/-! Constant-level dependency cones of the ported group A (IV-6 one-row core)
and group B (II-6 initial segment) theorems, measured in Lineages on the
ported copies. Same traversal as `../L-iv6port/ConeLineages.lean`: every
constant reachable from the roots through types and values, as
`#print axioms` does; then the modules owning at least one such constant.
Run from `logic-lineages/lean` with `lake env lean <this file>`. -/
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

def coneReport (label : String) (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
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
  let old := ported.filter (fun p => (`Proofs.Dec12.IV6).isPrefixOf p.1)
  let coreA := ported.filter (fun p => (`Proofs.Dec12.IV6Core).isPrefixOf p.1 && p.1 != `Proofs.Dec12.IV6Core)
  let coreB := ported.filter (fun p => (`Proofs.Dec12.II6).isPrefixOf p.1)
  logInfo m!"=== {label} ROOTS {roots}"
  logInfo m!"{label} CONSTANTS {seen.size}"
  logInfo m!"{label} PORTED_UNITY_MODULES already_in_IV6={old.size} in_IV6Core={coreA.size} in_II6={coreB.size} new_beyond_IV6={coreA.size + coreB.size}"
  for (m, k) in ported do logInfo m!"{label} U {m} {k}"
  logInfo m!"{label} LINEAGES_MODULES_OWNING_A_USED_CONSTANT {lineages.size}"
  for (m, k) in lineages do logInfo m!"{label} P {m} {k}"
  logInfo m!"{label} UNITY_NAMED_CONSTANTS {unityNames.size}"
  for (c, m) in unityNames.qsort (fun a b => a.1.toString < b.1.toString) do
    logInfo m!"{label} C {c} @ {m}"

run_cmd (coneReport "A"
  [`LogicUnity.CrossRepo.one_row_core, `LogicUnity.CrossRepo.one_row_core_type,
   `LogicUnity.CrossRepo.iv6_iff_one_row_core_type,
   `LogicUnity.CrossRepo.one_row_core_strict_subset,
   `LogicUnity.CrossRepo.iv6_iff_least_unbounded,
   `Proofs.N61.one_row_core, `Proofs.N61.one_row_core_type,
   `Proofs.N61.iv6_iff_one_row_core_type, `Proofs.N61.one_row_core_strict_subset,
   `Proofs.N61.iv6_iff_least_unbounded])

run_cmd (coneReport "B"
  [`LogicUnity.CrossRepo.signed_core_below_firstIncomingLimit,
   `LogicUnity.CrossRepo.firstIncomingLimit_eq_enumOrd,
   `LogicUnity.CrossRepo.ii6_intersection_omega_lt_coreType,
   `LogicUnity.CrossRepo.first_source_iff_finite_levels,
   `Proofs.N61.signed_core_below_firstIncomingLimit,
   `Proofs.N61.firstIncomingLimit_eq_enumOrd,
   `Proofs.N61.ii6_signed_core_below_intersection_omega,
   `Proofs.N61.ii6_intersection_omega_lt_coreType,
   `Proofs.N61.first_source_iff_finite_levels])

-- group B without the fourth theorem: the three statements that live in LevelCore
run_cmd (coneReport "B3"
  [`LogicUnity.CrossRepo.signed_core_below_firstIncomingLimit,
   `LogicUnity.CrossRepo.firstIncomingLimit_eq_enumOrd,
   `LogicUnity.CrossRepo.ii6_intersection_omega_lt_coreType])

run_cmd do
  let env ← getEnv
  let all := env.header.moduleNames.filter (fun m => (`Proofs.Dec12).isPrefixOf m)
  logInfo m!"IMPORTED_Dec12_MODULES {all}"
