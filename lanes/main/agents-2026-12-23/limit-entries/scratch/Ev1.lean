import LogicUnity.CrossRepo.RoadCrossRootBackBlocksNames
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above
set_option linter.all false
def adv := advance
#eval decide (Count.farQ = stem ++ adv (adv Count.coreU))
#eval decide (Count.farQ.take 11 = stem ++ adv Count.coreU)
#eval decide (Count.eightT = stem ++ adv Count.cubeU)
#eval decide (Count.farP = stem ++ closeAt Count.coreU (epsStep (slot Count.coreU)))
#eval (List.range 3).map fun m => decide (LogicUnity.TrackA.Raw.rawStep Count.farP m = some (stem ++ adv^[2^(m+1)] Count.coreU))
#eval (leafCB Count.coreU, leafCB (adv Count.coreU), leafCB [nodeRow 3 4], leafCB (adv [nodeRow 3 4]))
#eval (Comp.rdP Count.coreU).isSome
