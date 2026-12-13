import LogicUnity.Lanes.AstraA8.HistorySharedPacketFacesExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.map_demanded_sweep_tail
#check Real.pay_inside_shared_packet
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.next_actual_packet_row
#check Real.unshared_high_face_at_paid_anchor
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample.actual_shared_even_packet_prefix
#check LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample.actual_unshared_face_uses_last_common_anchor

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryDemandedRoutes",
    "LogicUnity.Lanes.AstraA8.HistorySharedPacketFaces",
    "LogicUnity.Lanes.AstraA8.HistoryUnsharedFaceAnchor",
    "LogicUnity.Lanes.AstraA8.HistorySharedPacketFacesExample"]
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
    logInfo m!"I1_SHARED_PACKET_FACES_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete shared packet faces audit"
  logInfo m!"I1_SHARED_PACKET_FACES_CHECKED {modules.size} {declarations.length} {theorems}"
