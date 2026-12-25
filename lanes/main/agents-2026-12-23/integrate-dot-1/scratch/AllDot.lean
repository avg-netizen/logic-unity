import LogicUnity.CrossRepo.DotIClosurePositiveRepairFiniteTargetLower
import LogicUnity.CrossRepo.DotRankMovingHeaderDouble
import LogicUnity.CrossRepo.DotRankMovingHeaderNativePair
import LogicUnity.CrossRepo.DotRankMovingHeaderRouteReturn
import LogicUnity.CrossRepo.DotRankWidthFiveReplayOver
import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlainFrame
import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamCopy
import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamRanked
import LogicUnity.CrossRepo.DotWitnessRaisedBandFork
import LogicUnity.CrossRepo.DotWitnessRaisedBandSourceClass
import LogicUnity.CrossRepo.DotRankMovingHeaderD2Reduction
import LogicUnity.CrossRepo.DotRankMovingHeaderAliasClass
import LogicUnity.CrossRepo.DotRankMovingHeaderPairAlias
import LogicUnity.CrossRepo.DotRankMovingHeaderLooseAliasClass
/-! All modules of own.txt in one import, and their axioms (from last-build/scratch/All.lean). -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let own : NameSet := (← IO.FS.lines "own.txt").foldl (fun s l => if l == "" then s else s.insert l.toName) {}
  let mut todo : Array Name := #[]
  let mut mods : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if own.contains m then
      mods := mods.succ
      todo := todo ++ d.constNames
  let start := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut thms : Nat := 0
  while todo.size > 0 do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.checked.get.find? c | throwError "unknown {c}"
    for e in i.type.getUsedConstants do unless seen.contains e do todo := todo.push e
    if let some v := i.value? (allowOpaque := true) then
      for e in v.getUsedConstants do unless seen.contains e do todo := todo.push e
    match i with
    | .axiomInfo _ => axs := axs.push c
    | .thmInfo _ => thms := thms.succ
    | .inductInfo v => for e in v.ctors do unless seen.contains e do todo := todo.push e
    | _ => pure ()
  IO.println (String.intercalate " " ["modules", toString mods, "constants in them", toString start, "reached", toString seen.size, "theorems among these", toString thms, "modules imported", toString env.header.moduleNames.size, "axioms", toString axs.toList])

#check @LogicUnity.CrossRepo.DotIClosurePositiveRepair.classIII_core_failure_or_unbounded_between
#print axioms LogicUnity.CrossRepo.DotIClosurePositiveRepair.classIII_core_failure_or_unbounded_between
#check @LogicUnity.CrossRepo.DotIClosurePositiveRepair.first_positive_failure_wide_loss_or_unbounded_crossing
#print axioms LogicUnity.CrossRepo.DotIClosurePositiveRepair.first_positive_failure_wide_loss_or_unbounded_crossing
#check @LogicUnity.CrossRepo.DotIClosurePositiveRepair.lower_to_finite_target
#print axioms LogicUnity.CrossRepo.DotIClosurePositiveRepair.lower_to_finite_target
#check @LogicUnity.CrossRepo.DotRankWidthFiveReplay.over_grow
#print axioms LogicUnity.CrossRepo.DotRankWidthFiveReplay.over_grow
#check @LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_grow
#print axioms LogicUnity.CrossRepo.DotRankWidthFiveReplay.close2_grow
#check @LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_decorated_ranked
#print axioms LogicUnity.CrossRepo.DotRankWidthFiveReplay.ladder_decorated_ranked
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_block_relayHistory
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.dot_block_relayHistory
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_route_frames
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_route_frames
#check @LogicUnity.CrossRepo.DotWitnessRaisedBand.two_sources_no_fork
#print axioms LogicUnity.CrossRepo.DotWitnessRaisedBand.two_sources_no_fork
#check @LogicUnity.CrossRepo.DotWitnessRaisedBand.no_fork_four
#print axioms LogicUnity.CrossRepo.DotWitnessRaisedBand.no_fork_four
#check @LogicUnity.CrossRepo.DotWitnessRaisedBand.every_four_sixteen
#print axioms LogicUnity.CrossRepo.DotWitnessRaisedBand.every_four_sixteen
#check @LogicUnity.CrossRepo.DotWitnessRaisedBand.consecutive_every
#print axioms LogicUnity.CrossRepo.DotWitnessRaisedBand.consecutive_every
#check @LogicUnity.CrossRepo.DotWitnessRaisedBand.second_source_iff
#print axioms LogicUnity.CrossRepo.DotWitnessRaisedBand.second_source_iff
#check @LogicUnity.CrossRepo.DotRankMovingHeaderD2.D2_rank_iff_stripes
#print axioms LogicUnity.CrossRepo.DotRankMovingHeaderD2.D2_rank_iff_stripes
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dotAnyMacroClass
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dotAnyPairClass
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_loose_route_frames
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dotLooseAnyMacroClass
