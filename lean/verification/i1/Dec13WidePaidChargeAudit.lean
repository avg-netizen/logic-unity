import LogicUnity.Lanes.AstraA8.HistoryWidePaidCharge
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
#check lowerReceipts_card_map
#check wide_paid_rank_or_charged_exit
#check Obstruction.full_paid_charged_step
#check Obstruction.full_paid_actual_exit
#check charged_chain_needs_regrowth

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryWidePaidCharge"]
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
    logInfo m!"I1_WIDE_PAID_CHARGE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete wide paid charge audit"
  logInfo m!"I1_WIDE_PAID_CHARGE_CHECKED {modules.size} {declarations.length} {theorems}"
