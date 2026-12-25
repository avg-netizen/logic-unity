import LogicUnity.CrossRepo.DotWitnessForkRecordBoundaryEvery
import LogicUnity.CrossRepo.DotWitnessForkRecordLadder
import LogicUnity.CrossRepo.DotWitnessGeneralRecordEscape
import LogicUnity.CrossRepo.DotRankRelativeMacroD2Rich
import LogicUnity.CrossRepo.DotRankD2OuterFourthRoute
/-! All modules of own.txt in one import, and their axioms (as in integrate-dot-1). -/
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

#check @LogicUnity.CrossRepo.DotWitnessForkRecord.eight_every_through_sixtyfour
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.eight_every_through_sixtyfour
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.every_fourfold_through_eight_of_unscaled
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.every_fourfold_through_eight_of_unscaled
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.large_source_strict_price
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.large_source_strict_price
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.bad_four_iff_midpoint
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.bad_four_iff_midpoint
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.live_record
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.live_record
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.first_record
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.first_record
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.earlier_iff_alt_or_relative
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.earlier_iff_alt_or_relative
#check @LogicUnity.CrossRepo.DotWitnessForkRecord.two_scales_record
#print axioms LogicUnity.CrossRepo.DotWitnessForkRecord.two_scales_record
#check @LogicUnity.CrossRepo.RealizeCompletion.Step.universal_iff_numeric
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.universal_iff_numeric
#check @LogicUnity.CrossRepo.RealizeCompletion.Step.every_step_first
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.every_step_first
#check @LogicUnity.CrossRepo.RealizeCompletion.Step.every_reply_recurs
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.every_reply_recurs
#check @LogicUnity.CrossRepo.DotWitnessGeneralRecord.eventual_front_eq
#print axioms LogicUnity.CrossRepo.DotWitnessGeneralRecord.eventual_front_eq
#check @LogicUnity.CrossRepo.DotWitnessGeneralRecord.eventual_first_test
#print axioms LogicUnity.CrossRepo.DotWitnessGeneralRecord.eventual_first_test
#check @LogicUnity.CrossRepo.DotWitnessGeneralRecord.First.latest_reply
#print axioms LogicUnity.CrossRepo.DotWitnessGeneralRecord.First.latest_reply
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_flex_good_pair
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_flex_good_pair
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_root_face_copies
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_root_face_copies
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_root_rep_block
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_root_rep_block
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_ready
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_ready
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_red
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_red
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_rich
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_rich
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_stem
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_stripes_stem
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_excess0_rich
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_excess0_rich
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_direct_two_aim_rich
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_direct_two_aim_rich
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_direct_close_alias_rich
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.dot_direct_close_alias_rich
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.alias_close2_grow
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.alias_close2_grow
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_first_close_rich
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_first_close_rich
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_first_close_red
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_first_close_red
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_fourth_route
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2.D2_fourth_route
#check @LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_close_alias_route
#print axioms LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.dot_close_alias_route

open LogicUnity.CrossRepo LogicUnity.CrossRepo.RealizeCompletion LogicUnity.CrossRepo.RealizeCompletion.Raised
/-- The settled band d = 8 is not empty: q = 64, n = 32, layout [2]. -/
theorem r64 : Range 64 8 32 := ⟨⟨by decide,by decide,⟨6,rfl⟩,⟨3,rfl⟩⟩,by decide,by decide⟩
example (H : LogicUnity.CrossRepo.AppDyadicCritical.Leveled) : Pass H 64 8 32 [2] :=
  DotWitnessForkRecord.eight_every_through_sixtyfour r64 H (by decide) [2] (singleton (by decide) (by decide)) (by decide)
/-- The hypothesis of the general theorem fails for d = 16. -/
example : ¬ Fork 0 (2^2) (4*2^2) := GeminiWitnessForwardFiveD.no_fork_d4_lt_32 (by decide) (by decide)
