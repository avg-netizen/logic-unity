import LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check packet_return_opening
#check literal_quiet_return
#check PacketExample.queried_seam_failure_is_quiet

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryPacketArchive", "LogicUnity.Lanes.AstraA8.HistoryPacketPlacement", "LogicUnity.Lanes.AstraA8.HistoryPacketReturn", "LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample"]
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
    logInfo m!"I1_PACKET_RETURN_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete packet return audit"
  logInfo m!"I1_PACKET_RETURN_CHECKED {modules.size} {declarations.length} {theorems}"
