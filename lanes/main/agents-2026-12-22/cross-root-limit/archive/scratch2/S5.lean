import LogicUnity.CrossRepo.RoadCrossRootLimitShapes
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach
def B0 : Pat := pb epsStep 0
def rt : Pat := stem ++ (B0 ++ Product.attach (extendBy [] (atBlock factorRows)) epsStep (slot B0))
def kind (c : Raw.Case) : String :=
  match c with | .zero => "zero" | .del => "del" | .successor => "succ" | .limit => "limit" | .M => "M"
#eval (rt.length, kind (Raw.case rt), OmegaLinedSeeds.patternSyntax rt, pureOK rt, recognized epsStep rt)
#eval (recognized epsStep (stem ++ B0), recognized epsStep (stem ++ mRows epsStep), recognized epsStep (stem ++ factorRows))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
