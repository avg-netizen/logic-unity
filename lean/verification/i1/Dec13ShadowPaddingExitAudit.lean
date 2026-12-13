import LogicUnity.Lanes.AstraA8.HistoryShadowLimitExample
import LogicUnity.Lanes.AstraA8.HistoryShadowPaddingExit
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check duplicateIter_actual
#check shadow_E_copies
#check shadow_aligned_limit
#check shadow_aligned_clean_clause
#check shadow_failure_reaches_padding
#check PacketExample.actual_limit_repeats_trailing_padding

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryShadowLimit",
    "LogicUnity.Lanes.AstraA8.HistoryShadowLimitExample",
    "LogicUnity.Lanes.AstraA8.HistoryShadowPaddingExit"]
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
    logInfo m!"I1_SHADOW_PADDING_EXIT_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete shadow padding exit audit"
  logInfo m!"I1_SHADOW_PADDING_EXIT_CHECKED {modules.size} {declarations.length} {theorems}"
