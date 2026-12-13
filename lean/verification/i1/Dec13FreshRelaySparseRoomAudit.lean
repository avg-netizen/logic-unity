import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySparseRoomExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.supported_sparse_relay_head_gap
#check Worlds.supported_sparse_advance_shrinks_room
#check PacketExample.sparse_room_with_unused_gap_and_reminted_row

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelaySparseRoom",
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelaySparseRoomExample"]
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
    logInfo m!"I1_FRESH_RELAY_SPARSE_ROOM_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh relay sparse room audit"
  logInfo m!"I1_FRESH_RELAY_SPARSE_ROOM_CHECKED {modules.size} {declarations.length} {theorems}"
