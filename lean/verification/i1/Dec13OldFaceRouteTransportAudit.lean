import LogicUnity.Lanes.AstraA8.HistoryOldFaceRouteTransportExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.old_completion_routes_prefix_matched
#check Worlds.old_field_at_matched_face
#check PacketExample.unequal_faces_same_old_depth

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryOldFaceRouteTransport",
    "LogicUnity.Lanes.AstraA8.HistoryOldFaceRouteTransportExample"]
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
    logInfo m!"I1_OLD_FACE_ROUTE_TRANSPORT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete archive mass guard audit"
  logInfo m!"I1_OLD_FACE_ROUTE_TRANSPORT_CHECKED {modules.size} {declarations.length} {theorems}"
