import LogicUnity.Lanes.AstraA8.HistoryClippedReframeExample
import LogicUnity.Lanes.AstraA8.HistoryPacketReturnExample
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check ClippedArchive.append_suffix
#check ClippedArchive.comp
#check mixed_reframing_accessible
#check DemandedExample.actual_cut_switch

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryClippedReframe", "LogicUnity.Lanes.AstraA8.HistoryClippedReframeExample"]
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
    logInfo m!"I1_CLIPPED_REFRAME_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete clipped reframe audit"
  logInfo m!"I1_CLIPPED_REFRAME_CHECKED {modules.size} {declarations.length} {theorems}"
