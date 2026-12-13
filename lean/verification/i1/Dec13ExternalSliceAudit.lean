import LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebindExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check matched_span_affine
#check matched_slice_M
#check Worlds.minimize_complete_block
#check matched_external_debt_has_native_clear_loss
#check PacketExample.external_slice_rebind_control

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryCompleteRankDebt", "LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebind", "LogicUnity.Lanes.AstraA8.HistoryExternalSliceRebindExample"]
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
    logInfo m!"I1_EXTERNAL_SLICE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete external slice audit"
  logInfo m!"I1_EXTERNAL_SLICE_CHECKED {modules.size} {declarations.length} {theorems}"
