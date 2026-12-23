import OpsPart
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen CNam
#eval (parts (1:CNam)).length
#eval (parts ((1:CNam).mulW+3•1)).length
#eval decide ((parts ((1:CNam).mulW+3•1)) = [(1:CNam).mulW,1,1,1])
