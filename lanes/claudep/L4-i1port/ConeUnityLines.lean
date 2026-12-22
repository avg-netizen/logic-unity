import LogicUnity.CrossRepo.RawRelativeClosure

/-! Source lines of the declarations in the constant cone of the general I-1
reductions, measured on Unity's existing compiled files (read only). For each
reached Unity constant with a recorded declaration range, the range
(start line, end line) is collected; ranges are deduplicated per module and
their lengths summed. This is the size of a declaration-subset port, without
headers, `namespace`/`open`/`variable` lines and blank lines between
declarations.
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

def lineReport (label : String) (roots : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for r in roots do
    unless env.contains r do throwError "missing root {r}"
  let (_, seen) := (roots.forM (coneVisit env)).run {}
  let mods := env.header.moduleNames
  let mut ranges : Std.HashMap Name (Std.HashMap Nat Nat) := {}
  let mut noRange : Nat := 0
  let mut nconst : Nat := 0
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      if m.getRoot == `LogicUnity then
        nconst := nconst + 1
        match ← liftCoreM (findDeclarationRanges? c) with
        | some r =>
          let a := r.range.pos.line
          let b := r.range.endPos.line
          let cur := ranges.getD m {}
          ranges := ranges.insert m (cur.insert a (max b (cur.getD a 0)))
        | none => noRange := noRange + 1
    | none => pure ()
  let sorted := ranges.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut total := 0
  let mut decls := 0
  logInfo m!"=== {label} LINES"
  for (m, rs) in sorted do
    let k := rs.fold (fun acc a b => acc + (b - a + 1)) 0
    total := total + k
    decls := decls + rs.size
    logInfo m!"{label} L {m} decls={rs.size} lines={k}"
  logInfo m!"{label} TOTAL modules={sorted.size} unity_constants={nconst} declarations={decls} lines={total} constants_without_range={noRange}"

def nsPA : Name := `LogicUnity.CrossRepo.RawPointerAccessible
def nsTC : Name := `LogicUnity.CrossRepo.RawTransientClosure
def nsRC : Name := `LogicUnity.CrossRepo.RawRelativeClosure

run_cmd (lineReport "ALL7"
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
run_cmd (lineReport "SIX"
  [nsPA ++ `pointer_words_accessible,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under])
run_cmd (lineReport "PWA" [nsPA ++ `pointer_words_accessible])
run_cmd (lineReport "NORECM" [nsPA ++ `general_i1_iff_noRecurringM])
