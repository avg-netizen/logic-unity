import PlainMoreRows
import PlainMoreLeast
import PlainMoreClass
import PlainMoreCover

/-! # The statements of `RoadCrossRootPlainMore` hold -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore

/-- **All statements of `RoadCrossRootPlainMore` hold.** -/
theorem moreResults : MoreResults :=
  ⟨treeTheorem,⟨embedsRank,embedsNeedsNoV,embedsWqo⟩,⟨leastRows,leastComputed,rowOrder⟩,⟨canonKnown,canonRank,shortestKnown,shortestLow⟩,coveringKnown,outsideKnown,farKnown⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore.moreResults
