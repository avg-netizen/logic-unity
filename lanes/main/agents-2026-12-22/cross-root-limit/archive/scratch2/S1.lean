import LogicUnity.CrossRepo.RoadCrossRootLimitClose
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach

def noAns : Answers := fun _ => none
-- the twin and its sequences at the epsilon base
def tw : Pat := twinT factorRows factorRows 0
#eval (M0.length, tw.length, (twinS factorRows factorRows 0 1).length, baseOf M0 == mRows epsStep)
#eval (Raw.case tw == .limit, recognized epsStep tw, recognized epsStep (stem ++ pb epsStep 0))
#eval (transFirst 2 (stem ++ mRows epsStep)).isSome
#eval (transFirst 2 (stem ++ factorRows)).isSome
#eval (transFirst 2 (twinS factorRows factorRows 0 1)).isSome
#eval (transFirst 2 tw).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
