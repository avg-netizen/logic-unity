import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCommon

open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for m in [`LogicUnity.CrossRepo.RoadCrossRootMainTrackRes,`LogicUnity.CrossRepo.RoadCrossRootMainTrackResFrame,`LogicUnity.CrossRepo.RoadCrossRootMainTrackResCore,`LogicUnity.CrossRepo.RoadCrossRootMainTrackResCommon] do
    let some i := env.getModuleIdx? m | logInfo m!"no module {m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      let a ← Elab.Command.liftCoreM (collectAxioms c)
      if a.any (fun x => x != ``propext && x != ``Classical.choice && x != ``Quot.sound) then bad := bad.push c
  logInfo m!"{n} declarations in the new modules, with other axioms: {bad}"
open LogicUnity.CrossRepo.MainTrack
-- the hypotheses can be met: a family over the core with the frame whose arrows keep R₁
example (H : LogicUnity.CrossRepo.AppDyadicCritical.Leveled) : ∃ (F : Family.{0}) (v : F.Name → Ordinal.{0}), OverCore F v ∧ Keeps F v ∧ Frame H F :=
  ⟨_,_,moved_over H core_pos,⟨fun c x y => (((moved_keeps H core_pos free_zero).1 c x y).1).mpr,
    fun i x y => (((moved_keeps H core_pos free_zero).2 i x y).1).mpr⟩,moved_frame H core_pos⟩
-- the words really move names of patterns
example (H : LogicUnity.CrossRepo.AppDyadicCritical.Leveled) : ∃ x : (moved H core_pos).Name, ¬ (moved H core_pos).same ((moved H core_pos).skip 0 x) x :=
  ⟨_,fun h => (slot_zero (H := H) 0).ne' ((Frame.mark_same (moved_frame H core_pos) _ _).mp
    ((moved_frame H core_pos).equiv.trans ((moved_frame H core_pos).equiv.symm ((moved_frame H core_pos).mark_skip 0 0)) h))⟩
#print axioms split_iff
#print axioms core_no_laws
#print axioms moved_related
#print axioms cores_one_map
#print axioms patterns_ord_fail
#check @core_no_laws
#check @split_iff
#check @moved_related
