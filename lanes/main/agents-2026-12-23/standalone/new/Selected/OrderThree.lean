-- New file, not in the library. Author: Claude Opus 5.6.
import LogicUnity.CrossRepo.RoadOrderThreePlainProof

/-! `Results` of `RoadOrderThreePlain` without its last two parts, `WallsEnumerated` and `WallLaw`.
They are stated there but not proved in this project; their proofs are in the library. -/
namespace LogicUnity.OrderThree

theorem orderThree_without_wallsEnumerated_wallLaw :
    LeastCopy ∧ MinimalExactUnique ∧ Occurs ∧ LeastCopyAdd ∧ MinimalExactUniqueAdd ∧ OccursAdd ∧ LeastCopySet ∧ SameNotion ∧ CoresAgree ∧
      WallsAreValues ∧ WallsNotValues ∧ Gap ∧ CoreBound :=
  ⟨leastCopy, minimalExactUnique, occurs, leastCopyAdd, minimalExactUniqueAdd, occursAdd, leastCopySet, sameNotion, coresAgree,
    wallsAreValues, wallsNotValues, gap, coreBound⟩

/-- With `WallsEnumerated` and `WallLaw` this is all of `Results`. -/
theorem results_iff_wallsEnumerated_wallLaw : Results ↔ WallsEnumerated ∧ WallLaw := by
  have := orderThree_without_wallsEnumerated_wallLaw
  unfold Results; tauto

end LogicUnity.OrderThree
