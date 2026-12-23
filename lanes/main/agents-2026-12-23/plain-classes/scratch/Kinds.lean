import LogicUnity.CrossRepo.RoadCrossRootPlainRead
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.BOPath.Above.Product
def s1 : Src := .mv .seed .seed
def s2 : Src := .mv .seed s1
def s3 : Src := .mv s1 s1
def show' (p : Src) := (p.lv4, p.ht4, (Src.im4 epsStep p).length, (LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.describe (epsStep 5) (stem ++ Src.im4 epsStep p)).isSome,
  decide (Src.im4 epsStep p = LogicUnity.CrossRepo.RoadCrossRoot.Plain.cBlock))
#eval show' .seed
#eval show' s1
#eval show' s2
#eval show' s3
#eval (LogicUnity.CrossRepo.RoadCrossRoot.Plain.overBlock LogicUnity.CrossRepo.RoadCrossRoot.Plain.cBlock LogicUnity.CrossRepo.RoadCrossRoot.Plain.cBlock 0 0, decide (LogicUnity.CrossRepo.RoadCrossRoot.Plain.overBlock LogicUnity.CrossRepo.RoadCrossRoot.Plain.cBlock LogicUnity.CrossRepo.RoadCrossRoot.Plain.cBlock 0 0 = Src.im4 epsStep s1))
