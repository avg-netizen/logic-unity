import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product
set_option linter.all false
def T := Back.inBT
#eval T 10 (stem++Count.coreU)
#eval (reprStr (case Count.farQ), reprStr (case Count.eightT), reprStr (case (Count.farQ.take 11)))
#eval (T 14 Count.eightT, T 14 Count.farQ, T 14 (Count.farQ.take 11))
#eval T 10 (Reg.tape .out)
#eval Wide.leafBF [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)]
example : T 6 Count.sevenT = some true := by decide +kernel
example : T 6 Count.eightT = some false := by decide +kernel
example : T 8 Count.farQ = some false := by decide +kernel
example : T 8 (Count.farQ.take 11) = some false := by decide +kernel
example : T 6 (Reg.tape .out) = some false := by decide +kernel
example : Wide.leafBF [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)] = true := by decide +kernel
