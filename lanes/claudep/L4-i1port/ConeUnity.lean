import LogicUnity.CrossRepo.RawRelativeClosure

/-! Constant-level dependency cones of the general I-1 reductions, measured on
Unity's existing compiled files (read only; nothing is built). Same traversal
as `../L-iv6port/Cone.lean`: every constant reachable from the roots through
types and values, as `#print axioms` does; then the modules owning at least
one such constant.
Run from `logic-unity/lean` with `lake env lean <this file>`. -/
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

def coneReport (label : String) (roots : List Name) (full : Bool := false) : CommandElabM Unit := do
  let env ← getEnv
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let (_, seen) := (roots.forM (coneVisit env)).run {}
  let mods := env.header.moduleNames
  let mut count : Std.HashMap Name Nat := {}
  let mut names : Array (Name × Name) := #[]
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      count := count.insert m (count.getD m 0 + 1)
      if m.getRoot == `LogicUnity then names := names.push (m, c)
    | none => pure ()
  let libs : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
      `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient]
  let sorted := count.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let unity := sorted.filter (fun p => p.1.getRoot == `LogicUnity)
  let other := sorted.filter (fun p => p.1.getRoot != `LogicUnity && !(p.1.getRoot ∈ libs))
  logInfo m!"=== {label} ROOTS {roots}"
  logInfo m!"{label} CONSTANTS {seen.size}"
  logInfo m!"{label} UNITY_MODULES {unity.size}"
  for (m, k) in unity do logInfo m!"{label} U {m} {k}"
  logInfo m!"{label} OTHER_NONLIB_MODULES {other.size}"
  for (m, k) in other do logInfo m!"{label} P {m} {k}"
  if full then
    for (m, c) in names.qsort (fun a b => a.1.toString < b.1.toString ||
        (a.1.toString == b.1.toString && a.2.toString < b.2.toString)) do
      logInfo m!"{label} C {m} :: {c}"

def nsPA : Name := `LogicUnity.CrossRepo.RawPointerAccessible
def nsTC : Name := `LogicUnity.CrossRepo.RawTransientClosure
def nsRC : Name := `LogicUnity.CrossRepo.RawRelativeClosure

run_cmd (coneReport "ALL7"
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under] true)

run_cmd (coneReport "PWA" [nsPA ++ `pointer_words_accessible])
run_cmd (coneReport "NORECM" [nsPA ++ `general_i1_iff_noRecurringM])
run_cmd (coneReport "PA2"
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM])
run_cmd (coneReport "TC_IFF" [nsTC ++ `general_i1_iff_transientClosure])
run_cmd (coneReport "TC_FRONTIER" [nsTC ++ `failure_has_transient_frontier])
run_cmd (coneReport "RC_RELATIVE" [nsRC ++ `relative_ranked])
run_cmd (coneReport "RC_UNDER" [nsRC ++ `ranked_of_under])
run_cmd (coneReport "RC_FRONTIER" [nsRC ++ `frontier_under])

-- sub-targets
run_cmd (coneReport "TC2"
  [nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier])
run_cmd (coneReport "RC3"
  [nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
run_cmd (coneReport "TC2_RC3"
  [nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
-- six of the seven: everything except `general_i1_iff_noRecurringM`
run_cmd (coneReport "SIX"
  [nsPA ++ `pointer_words_accessible,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
-- the direct ingredients of `general_i1_iff_noRecurringM`
run_cmd (coneReport "PURE_RANKED" [nsPA ++ `pure_ranked])
run_cmd (coneReport "BEFOREM_ACC" [nsPA ++ `beforeM_accessible])

-- the definitions the statements mention, for scale
run_cmd (coneReport "DEFS"
  [`LogicUnity.TrackA.Raw.Pat, `LogicUnity.CrossRepo.RawCallOrder.rawStep,
   `LogicUnity.CrossRepo.RawBLPWellFormed.Valid, `LogicUnity.CrossRepo.RawMacroLeaves.Ranked,
   `LogicUnity.CrossRepo.RawNodeProjection.NoRecurringM,
   nsTC ++ `TransientClosure, nsRC ++ `RelClosure, nsRC ++ `CallClosed, nsRC ++ `Under])

run_cmd do
  let env ← getEnv
  let total := env.header.moduleNames.filter (fun m => m.getRoot == `LogicUnity)
  logInfo m!"UNITY_IMPORTED_TOTAL {total.size}"
