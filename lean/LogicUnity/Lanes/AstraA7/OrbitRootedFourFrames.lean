import LogicUnity.Lanes.AstraA7.OrbitRootedEleven
import LogicUnity.Lanes.AstraA7.OrbitRootedGrowth
import LogicUnity.Lanes.AstraA7.OrbitRootedNine

/-! The early four-pair stages all come from the single
rooted growth rule: three, two, one, and zero remaining
relay pairs. Their predecessor chains are read by the
later sampled W12. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem rooted_stage3_zero (l : Site) (a i h b : ℕ) :
    Allows (rooted 3) l [h,i,a] b (proposedStage l [h,i,a] b 0) :=
  rooted_frame_eleven l a i h b

theorem rooted_stage2_zero (l : Site) (a i h : ℕ) :
    Allows (rooted 2) l [i,a] h (proposedStage l [i,a] h 0) :=
  rooted_frame_nine l a i h

theorem rooted_stage2_one (l : Site) (a i h : ℕ) :
    Allows (rooted 2) l [i,a] h (proposedStage l [i,a] h 1) :=
  rooted_stage_growth l [i,a] h 0 (rooted_stage2_zero l a i)
    (rooted_stage3_zero l a i h)

theorem rooted_stage1_zero (l : Site) (a i : ℕ) :
    Allows (rooted 1) l [a] i (proposedStage l [a] i 0) :=
  rooted_read_cap l 1 a i []

theorem rooted_stage1_one (l : Site) (a i : ℕ) :
    Allows (rooted 1) l [a] i (proposedStage l [a] i 1) :=
  rooted_stage_growth l [a] i 0 (rooted_stage1_zero l a)
    (rooted_stage2_zero l a i)

theorem rooted_stage1_two (l : Site) (a i : ℕ) :
    Allows (rooted 1) l [a] i (proposedStage l [a] i 2) :=
  rooted_stage_growth l [a] i 1 (rooted_stage1_one l a)
    (rooted_stage2_one l a i)

theorem rooted_stage0_two (l : Site) (a : ℕ) :
    Allows (rooted 0) l [] a (proposedStage l [] a 2) :=
  two_pair_frame l a

theorem rooted_stage0_three (l : Site) (a : ℕ) :
    Allows (rooted 0) l [] a (proposedStage l [] a 3) :=
  rooted_stage_growth l [] a 2 (rooted_stage0_two l)
    (rooted_stage1_two l a)

#print axioms rooted_stage0_three
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
