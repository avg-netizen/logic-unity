import LogicUnity.Lanes.AstraA7.ParamBO
import LogicUnity.CrossRepo.RawCaseFaithful
import LogicUnity.CrossRepo.RawRelativeClosure

/-! Constant-level dependency cone of `pBO_has_rank` and the three
faithfulness lemmas, measured on Unity's existing compiled files (read only;
nothing is built). Same traversal as `../L4-i1port/ConeUnity.lean` and
`ConeUnityLines.lean`: every constant reachable from the roots through types
and values, as `#print axioms` does; then the modules owning at least one such
constant, and the source ranges of the reached Unity constants.

The pin `lean/verification/i1/BoRankedPin.lean` is not a compiled module, so
its three declarations are repeated here, verbatim, in a namespace.
Run from `logic-unity/lean` with `lake env lean <this file>`. -/
open Lean Elab Command

namespace ConeBO
open LogicUnity.TrackA LogicUnity.TrackA.Raw

def pBO : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
   ([2,5,6,7],1),([0,1,2,5,7,8],3)]

theorem named_bo_literal : LogicUnity.Lanes.AstraA.Named.bo=pBO := by decide

theorem pBO_has_rank : ∃ α,HasRankRaw pBO α :=
  named_bo_literal ▸
    LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.bo_ranked

end ConeBO

#print axioms ConeBO.pBO_has_rank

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
  let mut ranges : Std.HashMap Name (Std.HashMap Nat Nat) := {}
  let mut noRange : Nat := 0
  let mut nconst : Nat := 0
  for c in seen do
    match env.getModuleIdxFor? c with
    | some i =>
      let m := mods[i.toNat]!
      count := count.insert m (count.getD m 0 + 1)
      if m.getRoot == `LogicUnity then
        names := names.push (m, c)
        nconst := nconst + 1
        match ← liftCoreM (findDeclarationRanges? c) with
        | some r =>
          let a := r.range.pos.line
          let b := r.range.endPos.line
          let cur := ranges.getD m {}
          ranges := ranges.insert m (cur.insert a (max b (cur.getD a 0)))
        | none => noRange := noRange + 1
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
  let rsorted := ranges.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let mut total := 0
  let mut decls := 0
  for (m, rs) in rsorted do
    let k := rs.fold (fun acc a b => acc + (b - a + 1)) 0
    total := total + k
    decls := decls + rs.size
    logInfo m!"{label} L {m} decls={rs.size} lines={k}"
  logInfo m!"{label} TOTAL modules_with_range={rsorted.size} unity_constants={nconst} declarations={decls} lines={total} constants_without_range={noRange}"
  if full then
    for (m, c) in names.qsort (fun a b => a.1.toString < b.1.toString ||
        (a.1.toString == b.1.toString && a.2.toString < b.2.toString)) do
      logInfo m!"{label} C {m} :: {c}"

def nsPA : Name := `LogicUnity.CrossRepo.RawPointerAccessible
def nsTC : Name := `LogicUnity.CrossRepo.RawTransientClosure
def nsRC : Name := `LogicUnity.CrossRepo.RawRelativeClosure
def nsCF : Name := `LogicUnity.CrossRepo.RawCaseFaithful

def seven : List Name :=
  [nsPA ++ `pointer_words_accessible, nsPA ++ `general_i1_iff_noRecurringM,
   nsTC ++ `general_i1_iff_transientClosure, nsTC ++ `failure_has_transient_frontier,
   nsRC ++ `relative_ranked, nsRC ++ `ranked_of_under, nsRC ++ `frontier_under]

def four : List Name :=
  [`ConeBO.pBO_has_rank, nsCF ++ `copyable_of_kind, nsCF ++ `del_only_transient,
   nsCF ++ `case_eq_kind]

-- the task's cone: the pinned theorem with the three faithfulness lemmas
run_cmd (coneReport "BO4" four true)
-- the earlier port's cone, re-measured on today's compiled files
run_cmd (coneReport "ALL7" seven true)
-- both together: what `Proofs/Dec12/I1/` has to hold
run_cmd (coneReport "UNION11" (four ++ seven))
-- parts
run_cmd (coneReport "PBO" [`ConeBO.pBO_has_rank])
run_cmd (coneReport "FAITH3" [nsCF ++ `copyable_of_kind, nsCF ++ `del_only_transient,
   nsCF ++ `case_eq_kind])

run_cmd do
  let env ← getEnv
  let total := env.header.moduleNames.filter (fun m => m.getRoot == `LogicUnity)
  logInfo m!"UNITY_IMPORTED_TOTAL {total.size}"
