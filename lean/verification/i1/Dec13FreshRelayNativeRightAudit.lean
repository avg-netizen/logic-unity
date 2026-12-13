import LogicUnity.Lanes.AstraA8.HistoryFreshRelayNativeRightExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Worlds.reminted_affine_right_tail
#check Worlds.fresh_gap_right_donor_is_native
#check Worlds.fresh_right_predecessor_from_real
#check PacketExample.actual_remint_keeps_native_right_ancestor

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayNativeRight",
    "LogicUnity.Lanes.AstraA8.HistoryFreshRelayNativeRightExample"]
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
    logInfo m!"I1_FRESH_RELAY_NATIVE_RIGHT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete fresh relay native right audit"
  logInfo m!"I1_FRESH_RELAY_NATIVE_RIGHT_CHECKED {modules.size} {declarations.length} {theorems}"
