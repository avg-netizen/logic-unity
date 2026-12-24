import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RoadCrossRootWqoOpen
import LogicUnity.CrossRepo.GeminiCrossRootFourRanked
import LogicUnity.CrossRepo.GeminiCrossRootNamesBridge
import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
import LogicUnity.CrossRepo.GeminiCrossRootRestDecide3
import LogicUnity.CrossRepo.GeminiCrossRootCompareGap2
import LogicUnity.CrossRepo.GeminiCrossRootThirdJoint
import LogicUnity.CrossRepo.GeminiCrossRootLowerBound2Complete
import LogicUnity.CrossRepo.GeminiCrossRootLowPartClosure
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc
#eval (Count.long4 ++ Count.open4).length
#eval (Count.long4 ++ Count.open4).map fun P => (P, P.dropLast.all fun r => decide (r.1.length ≤ 4), LogicUnity.TrackA.Raw.case P == .successor)
#eval Count.out4
#check @GeminiCrossRootFourRanked.fourRanked
#check @GeminiCrossRootFourRanked.short_prefix_rank_le_one
#check @GeminiCrossRootEpsBlocks.blocksAbove
#check @GeminiCrossRootCompareGap2.not_compareA
#check @GeminiCrossRootCompareGap2.not_compareC
#check @GeminiCrossRootRestDecide3.decRestK
#check @GeminiCrossRootNamesBridge.mainQuestion_iff_comparesOn
#print GeminiCrossRootNamesBridge.HasNameMulPow
#print axioms GeminiCrossRootFourRanked.fourRanked
#print axioms GeminiCrossRootEpsBlocks.blocksAbove
#print axioms GeminiCrossRootCompareGap2.not_compareA
#print axioms GeminiCrossRootCompareGap2.not_compareC
#print axioms GeminiCrossRootRestDecide3.decRestK
#print axioms GeminiCrossRootNamesBridge.mainQuestion_iff_comparesOn
#print axioms GeminiCrossRootNamesBridge.namesC_of_mul_pow
