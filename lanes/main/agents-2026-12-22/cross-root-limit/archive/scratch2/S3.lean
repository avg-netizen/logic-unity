import LogicUnity.CrossRepo.RoadCrossRootLimitClose
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach

def B0 : Pat := pb epsStep 0
def L0 : ℕ → Pat := inscribe (atBlock factorRows) factorRows epsStep
def tw : Pat := twinT factorRows factorRows 0
def shR : Pat := stem ++ closeAt B0 (Product.withReader (atBlock factorRows) epsStep (slot B0))
def shS : Pat := stem ++ closeAt B0 (movePosition epsStep (slot B0))
def shS0 : Pat := stem ++ closeAt factorRows (movePosition epsStep (slot factorRows))
def shI : Pat := stem ++ closeAt B0 (Product.placed L0 factorRows (slot B0))
def shE : Pat := stem ++ closeAt factorRows (epsStep (slot factorRows))
def shY : Pat := stem ++ layer (slot B0 - 3) (img epsStep B0 factorRows factorRows) (shE.drop 3)
def shO : Pat := closingTape (tw.drop 3) factorRows factorRows
def shA : Pat := closingTape factorRows factorRows factorRows
def kind (c : Raw.Case) : String :=
  match c with | .zero => "zero" | .del => "del" | .successor => "succ" | .limit => "limit" | .M => "M"
def info (P : Pat) : ℕ × String × Bool × Bool × Bool × Bool × Bool :=
  (P.length, kind (Raw.case P), OmegaLinedSeeds.patternSyntax P, pureOK P, recognized epsStep P,
    (rawStep P 0).isSome, (rawStep P 3).isSome)
#eval info M0
#eval info tw
#eval info shR
#eval info shS
#eval info shS0
#eval info shI
#eval info shE
#eval info shY
#eval info shO
#eval info shA
#eval (family epsStep 0 == shS0, (family epsStep 0).length, kind (Raw.case (family epsStep 0)))
-- children of limit tapes are the finite sequences
#eval (rawStep shR 1 == some (stem ++ Product.sequence B0 (Product.withReader (atBlock factorRows) epsStep (slot B0)) 2),
       rawStep shI 1 == some (stem ++ Product.sequence B0 (Product.placed L0 factorRows (slot B0)) 2),
       rawStep shO 1 == some (stem ++ Product.sequence (tw.drop 3) (L0 (slot (tw.drop 3))) 2),
       rawStep M0 1 == some (stem ++ Product.sequence (mRows epsStep) (L0 (slot (mRows epsStep))) 2))
#eval ((List.range 4).map fun k => ((rawStep shY k).map List.length))
#eval ((List.range 4).map fun k => ((rawStep shR k).map List.length))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
