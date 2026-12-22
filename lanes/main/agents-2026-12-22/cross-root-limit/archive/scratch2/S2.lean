import LogicUnity.CrossRepo.RoadCrossRootLimitClose
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach

#eval (List.range 9).map fun n => (transComposite n (stem ++ factorRows)).isSome
#eval (List.range 9).map fun n => (transFirst n (stem ++ factorRows))
#eval (List.range 7).map fun n => (transComposite n (stem ++ mRows epsStep))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
