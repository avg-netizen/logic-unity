import LogicUnity.Lanes.AstraA8.HistoryScopedBandExample
import LogicUnity.Lanes.AstraA8.HistoryClippedReframeExample
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check scoped_test_accessible
#check scoped_literal_boundary
#check PacketExample.sparse_control_guard
#check PacketExample.sparse_literal_clip

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryScopedBand", "LogicUnity.Lanes.AstraA8.HistoryScopedBandExample", "LogicUnity.Lanes.AstraA8.HistoryMixedBand"]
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
    logInfo m!"I1_SCOPED_BAND_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete scoped band audit"
  logInfo m!"I1_SCOPED_BAND_CHECKED {modules.size} {declarations.length} {theorems}"
