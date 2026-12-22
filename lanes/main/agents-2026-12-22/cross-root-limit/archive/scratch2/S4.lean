import LogicUnity.CrossRepo.RoadCrossRootLimitClose
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach

def B0 : Pat := pb epsStep 0
def L0 : ℕ → Pat := inscribe (atBlock factorRows) factorRows epsStep
def tw : Pat := twinT factorRows factorRows 0
def Rd : ℕ → Pat := Product.withReader (atBlock factorRows) epsStep
def Ix : ℕ → Pat := Product.placed L0 factorRows
def kids (U : Pat) (L : ℕ → Pat) : List Bool :=
  (List.range 3).map fun k =>
    rawStep (stem ++ closeAt U (L (slot U))) k == some (stem ++ Product.sequence U (L (slot U)) (2^(k+1)))
#eval kids (mRows epsStep) L0
#eval kids B0 L0
#eval kids B0 Rd
#eval kids B0 (movePosition epsStep)
#eval kids B0 Ix
#eval kids (tw.drop 3) L0
#eval kids factorRows L0
-- twin sequences are chain-shaped: seqB steps
#eval (twinS factorRows factorRows 0 0 == stem ++ img epsStep B0 factorRows factorRows)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
