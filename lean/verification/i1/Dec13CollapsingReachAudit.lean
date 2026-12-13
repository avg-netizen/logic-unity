import LogicUnity.CrossRepo.StepwiseWindowAtlas
import Lean

open LogicUnity.CrossRepo
open StepwiseCollapsingSyntax
#check Code.principalReach
#check Code.reach_core
#check Core.valueEmbedding
#check Core.signedOne_sound
#check StepwiseWindowAtlas.signed_window_exact
#check StepwiseWindowAtlas.exact_window_rank
#check StepwiseWindowAtlas.eventually_find_exact

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.CrossRepo.StepwiseRelativeCode",
    "LogicUnity.CrossRepo.StepwiseCarlsonReach",
    "LogicUnity.CrossRepo.StepwiseCoreOrder",
    "LogicUnity.CrossRepo.StepwiseReachSound",
    "LogicUnity.CrossRepo.StepwiseWindowAtlas"]
  let owned := fun n : Name => wanted.contains n.toString
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems+1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_COLLAPSING_REACH_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete collapsing reach and atlas audit"
  logInfo m!"I1_COLLAPSING_REACH_CHECKED {modules.size} {declarations.length} {theorems}"
