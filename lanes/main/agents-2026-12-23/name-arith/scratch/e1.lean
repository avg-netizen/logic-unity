import OpsNam
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open CNam
#eval (0:CNam).1
#eval (1:CNam).1
#eval ((1:CNam)+1).1
#eval ((1:CNam)+1).kindC
#eval (1:CNam).mulW.1
#eval (1:CNam).mulW.kindC
#eval ((1:CNam)+(1:CNam).mulW).1
#eval decide ((1:CNam)+(1:CNam).mulW = (1:CNam).mulW)
#eval (predC ((1:CNam)+1)).1
#eval ((1:CNam).mulW+1 - (1:CNam)).1
#eval (((1:CNam).mulW+3•(1:CNam)) - (1:CNam).mulW).1
#eval ((1:CNam).mulW.mulW+(1:CNam).mulW).1
