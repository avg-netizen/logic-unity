import LogicUnity.CrossRepo.RoadCrossRootLimit
import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product

set_option maxRecDepth 100000 in
theorem missed_not_recognized : recognized epsStep (missed epsStep) = false := by decide

set_option maxRecDepth 100000 in
theorem missed_len : (missed epsStep).length = 41 := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
