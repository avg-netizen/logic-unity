import LeafJoin
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.DotCrossRootGapTermAssembly (redundant)
open LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo
#eval (selfT 0).length
#eval epsT.length
#eval innT.length
#eval redundant.length
#eval (selfT 0).map (·.1)
#eval (DotCrossRootJunkWord.noteFor epsT).isSome
#eval (LogicUnity.CrossRepo.RoadCrossRoot.Calc.Mixed.Normal.describe (epsStep 5) epsT).isSome
