import LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPaletteExample
import Lean
open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.same_stamp_same_inputs
#check Worlds.generated_stage_external_input_palette
#check Worlds.generated_stage_external_input_count
#check PacketExample.actual_external_palette_counts_by_source

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPalette",
    "LogicUnity.Lanes.AstraA8.HistoryStageExternalInputPaletteExample"]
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
    logInfo m!"I1_STAGE_EXTERNAL_INPUT_PALETTE_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete stage external input palette audit"
  logInfo m!"I1_STAGE_EXTERNAL_INPUT_PALETTE_CHECKED {modules.size} {declarations.length} {theorems}"
