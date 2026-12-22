import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
set_option maxRecDepth 100000 in
theorem first_run : transMixedR epsStep 27 (first.tape epsStep) = some (0,moveWalk) := by
  decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
