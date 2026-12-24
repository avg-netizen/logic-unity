import LogicUnity.CrossRepo.RoadCrossRootOpsNames
import LogicUnity.CrossRepo.RoadCrossRootMainComp
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.BOPath.Above.Product
#eval factorRows
#eval LogicUnity.CrossRepo.BOPath.Above.Product.advance factorRows
#eval stem
def ds : Digits := [(([]:Pat),1)]
#eval emitDigits epsStep factorRows ds == LogicUnity.CrossRepo.BOPath.Above.Product.advance factorRows
#eval (List.range 12).map fun f => (digitsOk epsStep f ds, (tapePair epsStep f (emitDigits epsStep factorRows ds) (emitDigits epsStep factorRows ds ++ epsStep (slot (emitDigits epsStep factorRows ds)))).isSome)
#eval Encodable.encode ds
