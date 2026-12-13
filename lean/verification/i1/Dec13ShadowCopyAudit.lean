import LogicUnity.Lanes.AstraA8.HistoryShadowCopyExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check shadow_read_fits
#check shadow_clean_M_step
#check aligned_high_M_can_follow
#check aligned_high_M_accessible
#check RoleShadow.padding_terminal
#check PacketExample.literal_two_straddles_then_padding

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryShadowCopy",
    "LogicUnity.Lanes.AstraA8.HistoryShadowCopyExample"]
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
    logInfo m!"I1_SHADOW_COPY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete shadow copy audit"
  logInfo m!"I1_SHADOW_COPY_CHECKED {modules.size} {declarations.length} {theorems}"
