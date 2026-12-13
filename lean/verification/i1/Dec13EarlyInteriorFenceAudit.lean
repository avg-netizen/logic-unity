import LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFenceExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.early_root_fence_iff
#check Worlds.Real.pay_early_root_fence
#check Worlds.already_fenced_old_names
#check PacketExample.early_fence_preserves_real_passive_call

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFence",
    "LogicUnity.Lanes.AstraA8.HistoryEarlyInteriorFenceExample"]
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
    logInfo m!"I1_EARLY_INTERIOR_FENCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete early interior fence audit"
  logInfo m!"I1_EARLY_INTERIOR_FENCE_CHECKED {modules.size} {declarations.length} {theorems}"
