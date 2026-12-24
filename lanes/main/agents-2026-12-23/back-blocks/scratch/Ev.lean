import LogicUnity.CrossRepo.RoadCrossRootBackBlocksCls
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product
set_option linter.all false
def T := Back.inBT
#eval (T 10 Count.sevenT, T 10 Count.eightT, T 10 Count.farQ, T 10 (Count.farQ.take 11), T 10 Count.coreU)
#eval (T 10 Count.seven1, T 10 Count.seven2, T 10 (stem ++ product Count.cubeU Count.cubeU), T 10 (stem++layer 1 Count.cubeU Count.cubeU), T 10 (stem++Calc.ready (Calc.ready Count.cubeU)))
#eval (askB Count.leafAT 10 (stem ++ product Count.cubeU Count.cubeU), askB Count.leafAT 10 (stem++layer 1 Count.cubeU Count.cubeU), askB Count.leafAT 10 (stem++Calc.ready (Calc.ready Count.cubeU)))
#eval Count.open4.map fun P => (P, T 10 P, askB Count.leafAT 10 P)
#eval (Raw.case Count.farQ, Raw.case Count.eightT, Raw.case (Count.farQ.take 11))
