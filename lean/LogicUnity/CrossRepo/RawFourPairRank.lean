import LogicUnity.CrossRepo.RawFourPairRootedRelay
import LogicUnity.CrossRepo.RawFourPairTransplant
import LogicUnity.Lanes.AstraA7.OrbitRootedFourFrames

/-! Close the actual four-pair start tape: the early
rooted frames consume the full reflected late relay,
for every fundamental-sequence index. -/
namespace LogicUnity.CrossRepo.RawFourPairRank
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawStableFrontier RawMacroLeaves RawTransientClosure RawThreePairFirst
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8 LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open RawFourPairFixture RawFourPairTransplant RawFourPairRootedRelay RawTransplantShape

private def B0 := [Stages.pair 0 1 2]
private def T0 := proposedStage .start [] 3 3
private def T1 := proposedStage .start [3] 7 2
private def T2 := proposedStage .start [7,3] 11 1
private def T3 := proposedStage .start [11,7,3] 15 0
private def past := B0++T0++T1++T2

private theorem early_rooted : rooted 3 .start [11,7,3] past := by
  have l0 : rooted 0 .start [] B0 := ⟨rfl,(seed .start).anchor⟩
  have l1 : rooted 1 .start [3] (B0++T0) :=
    ⟨by decide,by simp,_,_,rfl,rfl,l0,rooted_stage0_three .start 3,block_root_head ..⟩
  have l2 : rooted 2 .start [7,3] (B0++T0++T1) :=
    ⟨by decide,by decide,_,_,rfl,rfl,l1,rooted_stage1_two .start 3 7,block_root_head ..⟩
  exact ⟨by decide,by decide,_,_,rfl,rfl,l2,rooted_stage2_one .start 3 7 11,block_root_head ..⟩

theorem four_stripes_ranked (n : ℕ)
    (v : Valid (first4.take 64++copies 65 [sAt 41 65] n))
    (s : Stable (first4.take 64++copies 65 [sAt 41 65] n)) :
    Ranked (first4.take 64++copies 65 [sAt 41 65] n) := by
  have a := red_at_outer_frame n past T3 (by decide) (by decide) (by decide)
    early_rooted (rooted_stage3_zero .start 3 7 11 15)
  change Ready .start (past++T3++((first4.take 64).drop 18++copies 65 [sAt 41 65] n)) at a
  have eq : firstRow++(past++T3++(first4.take 64).drop 18)=first4.take 64 := rfl
  apply a
  · rw [←List.append_assoc (past++T3),←List.append_assoc firstRow,eq]
    exact v
  · rw [←List.append_assoc (past++T3),←List.append_assoc firstRow,eq]
    exact s

private theorem limit_stable : Stable first4 := stable_of_local (by decide)

/-- There is no auxiliary Fresh, large-cardinal, or
bounded-expansion hypothesis. -/
theorem four_pairs_ranked : Ranked (Stages.startTape 4) := by
  suffices Ranked first4 by
    obtain ⟨a,r⟩ := this
    exact ⟨a,(rank_mChain first4_trace).mpr r⟩
  apply (ranked_iff_acc limit_valid).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨m,e⟩
  have child := first4_children m
  have same := Option.some.inj (e.symm.trans child)
  subst Q
  have v := raw_call_valid limit_valid child
  have s := raw_stable limit_valid limit_stable ⟨m,child⟩
  exact (ranked_iff_acc v).mp (four_stripes_ranked _ v s)

#print axioms four_pairs_ranked
end LogicUnity.CrossRepo.RawFourPairRank
