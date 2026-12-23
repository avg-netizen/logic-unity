import OpsEdgeMain
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose
#eval stem++zetaRows
#eval (stem++zetaRows).length
#eval pairR 1
#eval M (stem++zetaRows)
#eval M (pairR 1)
#eval stem++zetaStep
#eval M (stem++zetaStep)
#check @zetaStep_rank
