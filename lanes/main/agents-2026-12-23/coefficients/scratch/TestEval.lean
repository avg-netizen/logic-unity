import OpsInv
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
def showN : Option NONote → String | none => "none" | some f => toString f.1
def w1 : ONote := .oadd 1 1 0
#eval! showN (noteN 0)
#eval! showN (noteN 1)
#eval! showN (noteN (ofN (.ofNat 3)))
#eval! showN (noteN (ofN w1))
#eval! showN (noteN (ofN (.oadd w1 2 (.oadd 1 1 3))))
#eval! showN (noteN eps0N)
