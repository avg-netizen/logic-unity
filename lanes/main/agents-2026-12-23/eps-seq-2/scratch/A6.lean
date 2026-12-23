import LogicUnity.CrossRepo.RoadCrossRootWqoFprog
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
#eval decide (shiftIx (omW+omW) 0 = omW+powW 1)
#eval decide (shiftIx (omW+omW) 1 = omW+powW 3)
#eval decide (shiftIx omW 0 = powW 1)
#eval decide (fs omW 0 = powW 2)
