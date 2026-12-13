import LogicUnity.CrossRepo.BOReactivatedBridge
import LogicUnity.CrossRepo.RawI1NativeCoverage
import LogicUnity.CrossRepo.BOCalibrationEndpoint
import LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
import LogicUnity.CrossRepo.StepwiseWindowAtlas
import Lean

open LogicUnity.CrossRepo

#check LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.all_start_tapes_ranked
#check RawOutside805Rank.outside805_exact_rank
#check RawI1NativeCoverage.native_closure_ranked
#check RawI1NativeCoverage.rankable_outside_native_at_every_width
#check RawParametricOverlap.unbounded_nonnative_double_overlap
#check RawMixedWidthOverlap.literal_any_width_word
#check RawPayloadOverlap.literal_payload_product
#check RawFrozenSuffixCopy.rank_iff_cut_erasure
#check BOGainMultiplication.bo_has_compact_rank
#check BOStageMatchedRanks.pointwise_child_rank_eq
#check BOStageMatchedRanks.every_positive_bare_stage_exact
#check BOCalibrationEndpoint.calibration_iff
#check BOCalibrationEndpoint.literal_below_compact_limit
#check RawReactivationGrowth.fixed_point_lower
#check BOReactivatedBridge.compact_gain_bridge_reactivates
#check StepwiseWindowAtlas.eventually_find_exact

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitAllNativeStages",
    "LogicUnity.CrossRepo.RawNativeFamilyBoundary",
    "LogicUnity.CrossRepo.RawI1NativeCoverage",
    "LogicUnity.CrossRepo.RawDoubleOverlapPairs",
    "LogicUnity.CrossRepo.RawOutside805Rank",
    "LogicUnity.CrossRepo.RawDoubleOverlapAttach",
    "LogicUnity.CrossRepo.RawFrozenSuffixCopy",
    "LogicUnity.CrossRepo.RawFrozenSuffixExpand",
    "LogicUnity.CrossRepo.RawFrozenSuffixCompletion",
    "LogicUnity.CrossRepo.RawFrozenSuffixMoves",
    "LogicUnity.CrossRepo.RawFrozenSuffixStep",
    "LogicUnity.CrossRepo.RawFrozenSuffixRank",
    "LogicUnity.CrossRepo.RawMixedSeamExample",
    "LogicUnity.CrossRepo.RawParametricOverlap",
    "LogicUnity.CrossRepo.RawMixedWidthOverlap",
    "LogicUnity.CrossRepo.RawPayloadOverlap",
    "LogicUnity.CrossRepo.BOGainMultiplication",
    "LogicUnity.CrossRepo.BOStageMatchedRanks",
    "LogicUnity.CrossRepo.BOCalibrationEndpoint",
    "LogicUnity.CrossRepo.RawReactivationGrowth",
    "LogicUnity.CrossRepo.BOReactivatedPointer",
    "LogicUnity.CrossRepo.BOReactivatedBridge",
    "LogicUnity.CrossRepo.StepwiseWindowAtlas"]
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
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete December 13 Unity closeout audit"
  logInfo m!"I1_DEC13_CLOSEOUT_CHECKED {modules.size} {declarations.length} {theorems}"
