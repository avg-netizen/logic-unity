import LogicUnity.CrossRepo.RawRelativeClosure

/-! Whole-module closure of the general I-1 reductions, measured on Unity's
existing compiled files (read only; nothing is built). Starts from the
constant cone of the roots (as `ConeUnity.lean`); whenever a Unity module owns
a reached constant, every constant of that module becomes a root; repeat to a
fixpoint. The result is the set of Unity modules a port made of whole-file
copies needs, as far as constants go (it does not see tactics, notation or
attributes used only at elaboration time).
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

def moduleClosure (label : String) (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let mods := env.header.moduleNames
  -- constants of each Unity module
  let mut owned : Std.HashMap Name (Array Name) := {}
  for (c, _) in env.constants.map₁.toList do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      if m.getRoot == `LogicUnity then owned := owned.insert m ((owned.getD m #[]).push c)
    | none => pure ()
  let mut seen : NameSet := {}
  let mut done : NameSet := {}
  let mut work : List Name := roots
  let mut rounds := 0
  while !work.isEmpty do
    rounds := rounds + 1
    let (_, s) := (work.forM (coneVisit env)).run seen
    seen := s
    work := []
    let mut reached : NameSet := {}
    for c in seen do
      match env.getModuleIdxFor? c with
      | some i =>
        let m := mods[i.toNat]!
        if m.getRoot == `LogicUnity then reached := reached.insert m
      | none => pure ()
    for m in reached do
      unless done.contains m do
        done := done.insert m
        work := (owned.getD m #[]).toList ++ work
  let list := done.toList.map (·.toString) |>.toArray.qsort (· < ·)
  logInfo m!"=== {label} WHOLE_MODULE_CLOSURE {list.size} rounds={rounds}"
  for m in list do logInfo m!"{label} M {m}"

def nsPA : Name := `LogicUnity.CrossRepo.RawPointerAccessible
def nsTC : Name := `LogicUnity.CrossRepo.RawTransientClosure
def nsRC : Name := `LogicUnity.CrossRepo.RawRelativeClosure

run_cmd (moduleClosure "ALL7"
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
run_cmd (moduleClosure "SIX"
  [nsPA ++ `pointer_words_accessible,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
run_cmd (moduleClosure "PWA" [nsPA ++ `pointer_words_accessible])
run_cmd (moduleClosure "RC3"
  [nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
