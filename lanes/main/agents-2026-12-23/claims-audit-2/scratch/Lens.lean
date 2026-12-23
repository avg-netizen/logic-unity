import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootUniqOut
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo
open LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
example : (selfT 0).length = 15 ∧ epsT.length = 18 ∧ innT.length = 18 ∧ (stem ++ zetaStep).length = 10 ∧ T4.length = 4 ∧ base.length = 2 := by decide +kernel
example : mixT.rows.length = 46 ∧ letT.rows.length = 54 := by decide +kernel
open DotCrossRootGapTermAssembly in
example : (stem ++ redundant).length = 13 := by decide +kernel
