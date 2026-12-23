import OpsNamTape
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open CNam
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
theorem sT : OrdK (selfT 0) := .path (self_reach 0)
#eval kindK (selfT 0) sT
#eval (canonK (selfT 0) sT).length
#eval (sumK LogicUnity.CrossRepo.BOPath.Above.Product.stem (selfT 0) stemK_in sT) == canonK (selfT 0) sT
#eval sumK (selfT 0) LogicUnity.CrossRepo.BOPath.Above.Product.stem sT stemK_in
#eval kindK (sumK (selfT 0) LogicUnity.CrossRepo.BOPath.Above.Product.stem sT stemK_in) (tapeC_in _)
#eval (omegaK (selfT 0) sT)
