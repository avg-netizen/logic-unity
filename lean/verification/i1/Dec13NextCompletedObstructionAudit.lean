import LogicUnity.Lanes.AstraA8.HistoryNextCompletedObstructionExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check next_packet_exact
#check next_completed_obstruction_at_writer
#check Real.first_completed_read_obstruction
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample.actual_next_route_failure
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample.actual_next_packet_payment_failure

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefix",
    "LogicUnity.Lanes.AstraA8.HistoryNextCompletedObstruction",
    "LogicUnity.Lanes.AstraA8.HistoryNextCompletedObstructionExample"]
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
    logInfo m!"I1_NEXT_COMPLETED_OBSTRUCTION_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete next completed obstruction audit"
  logInfo m!"I1_NEXT_COMPLETED_OBSTRUCTION_CHECKED {modules.size} {declarations.length} {theorems}"
