import LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTailExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.interior_parking_ren
#check Worlds.Real.interior_and_tail_archives
#check Worlds.Real.park_interior_and_tail_self_read
#check PacketExample.park_both_dormant_regions_in_literally_fresh_call

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryBufferedSelfRead",
    "LogicUnity.Lanes.AstraA8.HistoryFreshExitRelay",
    "LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedReadExample",
    "LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTail",
    "LogicUnity.Lanes.AstraA8.HistoryParkInteriorAndTailExample"]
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
    logInfo m!"I1_PARK_INTERIOR_AND_TAIL_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete park interior and tail audit"
  logInfo m!"I1_PARK_INTERIOR_AND_TAIL_CHECKED {modules.size} {declarations.length} {theorems}"
