import LogicUnity.CrossRepo.RoadCrossRootWqoFprog
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
#eval decide (shiftIx (topN 0).mulW 0 = 3 • topN 0)
#eval decide (shiftIx (topN 0).mulW 1 = 5 • topN 0)
#eval decide (fs (topN 0).mulW 1 = 4 • topN 0)
#eval decide (shiftIx (topN 0).mulW.mulW 0 = 2 • (topN 0).mulW)
#eval decide (shiftIx (topN 1).mulW 1 = 5 • topN 1)
#eval decide (shiftIx (topN 1) 1 = fs (topN 1) 1)
#eval decide (shiftIx ((topN 1).mulW+omW) 1 = (topN 1).mulW+powW 3)
#eval decide (shiftIx (topN 0) 1 = fs (topN 0) 1)
#eval decide (shiftIx ((topN 1)+(topN 0).mulW) 1 = topN 1+ 4 • topN 0)
