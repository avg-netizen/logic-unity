import LogicUnity.Lanes.AstraA8.HistoryInsertedSpanExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check inserted_old_M_counterpart
#check inserted_accessible
#check inserted_failure_reaches_exit
#check straddling_inserted_span_length
#check PacketExample.inserted_old_open_packet
#check PacketExample.actual_straddle_strictly_longer

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryInsertedSpan",
    "LogicUnity.Lanes.AstraA8.HistoryInsertedSpanExample"]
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
    logInfo m!"I1_INSERTED_SPAN_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete inserted span audit"
  logInfo m!"I1_INSERTED_SPAN_CHECKED {modules.size} {declarations.length} {theorems}"
