import LogicUnity.CrossRepo.RoadCrossRootLimitExpr
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach
def B0 : Pat := pb epsStep 0
def L0 : ℕ → Pat := inscribe (atBlock factorRows) factorRows epsStep
def shape : SegE Unit → String
  | .atom _ => "s"
  | .cat a b => "(" ++ shape a ++ shape b ++ ")"
  | .rep a m => shape a ++ "^" ++ toString (m+1)
  | .cap a => "cap(" ++ shape a ++ ")"
def AL : Unit → ℕ → Pat := fun _ => L0
def AE : Unit → ℕ → Pat := fun _ => epsStep
def dU : ℕ → Unit := fun _ => ()
def segOf (P : Pat) : Pat := ((P.drop 3).drop (baseOf P).length).dropLast
def show' (A : Unit → ℕ → Pat) (P : Pat) (n : ℕ) : Option String :=
  (parseSeg A dU (baseOf P) (segOf P) n).map shape
-- the missed tape; inscribed step twice; inscribed step closed; base step words
#eval show' AL M0 4
#eval show' AL (stem ++ closeAt B0 (two L0 L0 (slot B0))) 40
#eval show' AL (stem ++ closeAt B0 (capStep L0 (slot B0))) 40
#eval show' AE (stem ++ closeAt B0 (two epsStep (capStep epsStep) (slot B0))) 200
#eval show' AE (stem ++ closeAt B0 (many epsStep 2 (slot B0))) 200
-- the interior pointer: not a closing row over an expression from its own prefix base
#eval show' AE (stem ++ closeAt (B0 ++ [BOGainMultiplication.stub (slot B0)]) [nodeRow (slot B0) (slot B0 + 1)]) 200
-- inscribed then base step: two different atoms, outside the one-atom grammar
#eval show' AL (stem ++ closeAt B0 (two L0 epsStep (slot B0))) 200
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
