import LogicUnity.CrossRepo.RoadCrossRootPlainWit
import LogicUnity.CrossRepo.RoadCrossRootOpsSlowEx
import LogicUnity.CrossRepo.RoadCrossRootUniqHalf
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above
def dA : Pat := RawTransientClosure.copies 3 Above.leaf 2 ++ [againRow 3 4]
#eval dA
#eval (Raw.M (base++dA))
#eval omegaPointer dA
#eval rawStep (omegaPointer dA) 0
#eval (rawStep (omegaPointer dA) 0).map List.length
#print Isolated
#print RawFrozenSuffixCopy.Isolated
#print Body
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
