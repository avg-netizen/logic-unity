import LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedReadExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.extend_padded_archive
#check Worlds.Real.clean_interior_buffered_rank
#check PacketExample.active_interstitial_buffer_pays_real_call
#check PacketExample.pinched_interior_buffer_still_owes_old_support

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedRead",
    "LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedReadExample"]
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
    logInfo m!"I1_INTERIOR_BUFFERED_READ_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete interior buffered read audit"
  logInfo m!"I1_INTERIOR_BUFFERED_READ_CHECKED {modules.size} {declarations.length} {theorems}"
