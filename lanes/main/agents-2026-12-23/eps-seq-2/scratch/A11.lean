import LogicUnity.CrossRepo.RoadCrossRootWqoFprog
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
#eval decide (shiftIx (topN 0).mulW 1 = 5 • topN 0)
#eval decide (shiftIx ((topN 0).mulW+omW) 0 = (topN 0).mulW+powW 1)
#eval decide (shiftIx (topN 0).mulW.mulW 0 = 2 • (topN 0).mulW)
