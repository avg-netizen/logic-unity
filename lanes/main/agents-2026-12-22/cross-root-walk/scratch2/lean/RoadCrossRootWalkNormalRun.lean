import LogicUnity.CrossRepo.RoadCrossRootWalkNormal
import LogicUnity.CrossRepo.RoadCrossRootWalkExec

/-!
# CROSS-ROOT: the normal form executed

`qiNormalizeC epsStep fuel i`, evaluated by the kernel.

* `seed_at_one`, `move_at_one`: the seed image and the image of `move seed seed`, named in
  root 1 by the navigator. `boundary_run`: the name of root 0 in root 1 (11 steps).
* `norm_seed`, `norm_move`: their normal forms are the names `seedWalk`, `moveWalk` of root 0
  that round 1 and `first_exec` found. `norm_raise`: the name of the stage-one tape
  `raise (move seed seed)` is its own normal form, in root 1. `norm_low`: below the fuel that
  the name of the smaller root needs, nothing is returned.
* `translate_normal`: translation followed by the normal form, on the raw tape of
  `move seed seed`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The image of `move seed seed`, named in root 1: one cut to the root 0, then `moveWalk`. -/
def moveWalk1 : List Step := .cut 16 :: moveWalk

def boundaryWalk : List Step :=
  [.cut 17,.call 0,.cut 17,.call 0,.cut 17,.call 0,.cut 17,.call 0,.cut 17,.call 0,.cut 17]

/-- In root 1 the navigator returns the same list of steps for the seed image as in root 0. -/
theorem seed_at_one : nameFor epsStep 7 1 (stem ++ factorRows) = some seedWalk := by
  decide +kernel

theorem move_at_one :
    nameFor epsStep 28 1 (stem ++ Src.im4 epsStep (.mv .seed .seed)) = some moveWalk1 := by
  decide +kernel

/-- The name of root 0 in root 1. -/
theorem boundary_run : nameFor epsStep 11 1 (family epsStep 0) = some boundaryWalk := by
  decide +kernel

/-- **The normal form of the name of the seed in root 1 is its name in root 0.** -/
theorem norm_seed : qiNormalizeC epsStep 11 (1,seedWalk) = some (0,seedWalk) := by
  decide +kernel

theorem norm_low : qiNormalizeC epsStep 10 (1,seedWalk) = none := by
  decide +kernel

theorem norm_move : qiNormalizeC epsStep 27 (1,moveWalk1) = some (0,moveWalk) := by
  decide +kernel

theorem norm_move0 : qiNormalizeC epsStep 27 (0,moveWalk) = some (0,moveWalk) := by
  decide +kernel

/-- The stage-one name is its own normal form: its ordinal has no name in root 0. -/
theorem norm_raise : qiNormalizeC epsStep 27 (1,raiseWalk) = some (1,raiseWalk) := by
  decide +kernel

/-- Translation and normal form, from the raw tape. -/
theorem translate_normal :
    (transMixedR epsStep 27 (first.tape epsStep)).bind (qiNormalizeC epsStep 27) =
      some (0,moveWalk) := by
  decide +kernel

/-- The rank of the stage-one tape has no name in root 0. -/
theorem raise_not_root_zero :
    ¬ ∃ c, denotes epsStep (0,c) (tRaise.rank (fun x => ε_ x)) := by
  have h := (qiNormalizeC_sound epsilon_jump raise_rank norm_raise).2 0
  intro x
  exact absurd (h.mp x) (by decide)

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.seed_at_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.move_at_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.boundary_run
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.norm_seed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.norm_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.norm_move
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.norm_move0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.norm_raise
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.translate_normal
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.raise_not_root_zero
