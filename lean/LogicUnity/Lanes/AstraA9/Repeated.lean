import LogicUnity.Lanes.AstraA9.FixedRoot
import LogicUnity.Lanes.AstraA7.ParamBase

/-! Use the persistent action of a bare book at its first installation.
The repetition induction is then internal to the resulting ranked block. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames (action)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open Uniform
variable {P Q H B U V D S T E : Pat} {r : R} {x y z i j k h n b c p : ℕ}

theorem repetition : Repetition := by
  intro n r
  have a := bare_under_block n
  have hh : 3<5+2*n := by omega
  obtain ⟨s,t,q⟩ := block_steps a
  exact (block_repeat hh a r).mp (q.mpr (install_acts hh (block_info a).2.1 r
    (Two.Param.bare_all _) (.step (.step a s) t)))

theorem bo_ranked : Ranked Named.bo := bo_iff_repetition.mpr repetition

theorem residual : Residual := bo_iff_residual.mp bo_ranked

theorem floor_ranked : Ranked Floor.F := floor_iff_small.mpr (bo_iff_small.mp bo_ranked)

theorem all_copies (hh : 3<h) (u : Under Floor.F (block P h))
    (a : Under P (U++[rt (U.length+1)])) (k : ℕ) : Ranked (many P h U k) :=
  ranked_under floor_ranked (under_trans u (many_under hh u a k))

#print axioms repetition
#print axioms bo_ranked
#print axioms residual
#print axioms floor_ranked
#print axioms all_copies
end LogicUnity.Lanes.AstraA9
