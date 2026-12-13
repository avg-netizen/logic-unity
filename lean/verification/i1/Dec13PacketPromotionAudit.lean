import LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt
import LogicUnity.Lanes.AstraA8.HistoryInternalClearExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check internal_ordinary_clear
#check internal_limit_clear
#check full_internal_counterpart_by_routes_with_clear
#check Worlds.minimize_complete_block
#check InternalClearExample.literal_internal_packet_promotes_source

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt", "LogicUnity.Lanes.AstraA8.HistoryProfileFullInternal", "LogicUnity.Lanes.AstraA8.HistoryInternalClear", "LogicUnity.Lanes.AstraA8.HistoryInternalClearExample"]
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
    logInfo m!"I1_PACKET_PROMOTION_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete packet promotion audit"
  logInfo m!"I1_PACKET_PROMOTION_CHECKED {modules.size} {declarations.length} {theorems}"
