import LogicUnity.Lanes.AstraA9.Repeated
import LogicUnity.Lanes.AstraA7.RepeatPointer
import LogicUnity.Lanes.AstraA7.ParamBO
import LogicUnity.Lanes.AstraA8.OverFrame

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

open AstraA8.Transform (LongFrame OverFrame bo_frame_tests)

theorem repetition_insertions : Repetition ↔
    ∀ n, Ranked (Floor.bare (n+1)) → Two.Insertions (Floor.bare (n+1)) (5+2*n) :=
  bo_iff_repetition.symm.trans Two.floor_insertions

theorem repetition_frames : Repetition ↔ LongFrame ∧ OverFrame :=
  bo_iff_repetition.symm.trans bo_frame_tests

#print axioms repetition_insertions
#print axioms repetition_frames
#print axioms Two.Param.bo_ranked
#print axioms AstraA8.Transform.bo_ranked
end LogicUnity.Lanes.AstraA9
