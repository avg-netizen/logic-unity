import LogicUnity.CrossRepo.RoadCrossRootLimitTwin
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach
def B0 : Pat := pb epsStep 0
def tw : Pat := twinT factorRows factorRows 0
def s1 : Src := .mv .seed .seed
#eval (goodBase B0 0, goodBase B0 1, goodBase factorRows 0, goodBase (mRows epsStep) 0)
#eval (s1.lv4, s1.code, goodBase (Src.im4 epsStep s1) 3, goodBase (Src.im4 epsStep s1) 2, recognized epsStep (stem ++ Src.im4 epsStep s1))
#eval (goodBase (seqB epsStep factorRows 0 1) 4, goodBase (seqB epsStep factorRows 1 0) 4, goodBase (tw.drop 3) 6)
#eval (baseOf (stem ++ closeAt B0 (Product.withReader (atBlock factorRows) epsStep (slot B0))) == B0)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
