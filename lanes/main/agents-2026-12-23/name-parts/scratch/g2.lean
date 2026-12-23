import OpsQuot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen CNam
def w : CNam := (1:CNam).mulW
#eval decide (nsum 1 w = w+1)
#eval decide (nsum (w+1) (w+1) = w+w+2•1)
#eval decide (omW.wmul = omW)
#eval decide ((w+3•1).divW = 1)
#eval (w+3•1).modW
#eval modN 2 (w+3•1)
#eval decide (divN 2 (w+3•1) = w+1)
