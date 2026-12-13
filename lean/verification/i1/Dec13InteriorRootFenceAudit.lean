import LogicUnity.Lanes.AstraA8.HistoryInteriorRootFenceExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.shifted_root_fence_iff
#check Worlds.Real.certify_after_interior_root_slots
#check PacketExample.paid_interior_fence_keeps_tight_suffix
#check PacketExample.passive_old_name_blocks_any_positive_fence

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryInteriorRootFence",
    "LogicUnity.Lanes.AstraA8.HistoryInteriorRootFenceExample"]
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
    logInfo m!"I1_INTERIOR_ROOT_FENCE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete interior root fence audit"
  logInfo m!"I1_INTERIOR_ROOT_FENCE_CHECKED {modules.size} {declarations.length} {theorems}"
