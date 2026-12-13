import LogicUnity.Lanes.AstraA8.WideMany
import LogicUnity.Lanes.AstraA8.WideBurst
import Lean

open LogicUnity.Lanes.AstraA8 LogicUnity.Lanes.AstraA8.Transform

example : LateClosure Six ↔ History.Fresh := History.fresh_iff
example : Squares ∧ TwoDonors ↔ History.Fresh := History.tests_iff
example (k : ℕ) (h : 2≤k) :
    LogicUnity.CrossRepo.RawMacroLeaves.Ranked (Wide.history k++[Wide.fan k]) :=
  (Wide.many_moves h).1

/- Module ownership check adapted from verification/i1/LaneAxiomAudit.lean
and the completion lane's Audit11.lean. -/
open Lean in
run_cmd do
  let env ← getEnv
  let files : List String := [
    "WideCopy",
    "WideCompletion",
    "WideCases",
    "WideTransport",
    "WideBurst",
    "HistoryWorld",
    "HistorySimple",
    "HistoryAction",
    "HistoryBudget",
    "HistoryDescent",
    "HistoryClosure",
    "HistoryWide",
    "HistoryBuild",
    "HistoryExamples",
    "WideMany"]
  let owned := fun n : Name => files.any fun f => n.toString == "LogicUnity.Lanes.AstraA8." ++ f
  let modules := env.header.moduleNames.filter owned
  let decls := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut hidden : Nat := 0
  for (name, info) in decls do
    if let .thmInfo _ := info then theorems := theorems + 1
    if name.toString.startsWith "_private." then hidden := hidden + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
  unless modules.size == 15 && theorems >= 109 do
    throwError "Unexpected module or theorem count"
  logInfo m!"Checked {modules.size} modules, {decls.length} declarations, {theorems} theorems, {hidden} private helpers"
