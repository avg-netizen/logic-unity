import LogicUnity.CrossRepo.RoadCrossRootPlainMoreRows
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreLeast
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreClass
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreCover

/-! # The statements of `RoadCrossRootPlainMore` hold -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

/-- **All statements of `RoadCrossRootPlainMore` hold.** -/
theorem moreResults : MoreResults :=
  ⟨treeTheorem,⟨embedsRank,embedsNeedsNoV,embedsWqo⟩,⟨leastRows,leastComputed,rowOrder⟩,⟨canonKnown,canonRank,shortestKnown,shortestLow⟩,coveringKnown,outsideKnown,farKnown⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
