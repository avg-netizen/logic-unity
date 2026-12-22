import LogicUnity.CrossRepo.RoadCrossRootLimitTwin
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach

def B0 : Pat := pb epsStep 0
def L0 : ℕ → Pat := inscribe (atBlock factorRows) factorRows epsStep
def Rd : ℕ → Pat := Product.withReader (atBlock factorRows) epsStep
def kind (c : Raw.Case) : String :=
  match c with | .zero => "zero" | .del => "del" | .successor => "succ" | .limit => "limit" | .M => "M"
def info (P : Pat) : ℕ × String × Bool × Bool × Bool :=
  (P.length, kind (Raw.case P), OmegaLinedSeeds.patternSyntax P, pureOK P, recognized epsStep P)
/-- two steps: S = A j ++ B (j + |A j|) -/
def two (A C : ℕ → Pat) (U : Pat) : Pat := A (slot U) ++ C (slot (U ++ A (slot U)))
def kidsS (U S : Pat) : List Bool :=
  (List.range 3).map fun k => rawStep (stem ++ closeAt U S) k == some (stem ++ Product.sequence U S (2^(k+1)))
-- same kind twice
#eval info (stem ++ closeAt B0 (two L0 L0 B0))
#eval kidsS B0 (two L0 L0 B0)
#eval (List.range 3).map fun k => rawStep (stem ++ closeAt B0 (two L0 L0 B0)) k == some (stem ++ Product.sequence B0 (L0 (slot B0)) (2^(k+2)))
-- mixed: inscribed then base step; inscribed then reader; reader then inscribed
#eval info (stem ++ closeAt B0 (two L0 epsStep B0))
#eval kidsS B0 (two L0 epsStep B0)
#eval info (stem ++ closeAt B0 (two L0 Rd B0))
#eval kidsS B0 (two L0 Rd B0)
#eval info (stem ++ closeAt B0 (two Rd L0 B0))
#eval kidsS B0 (two Rd L0 B0)
-- pointer into the interior of a step: last row points to row slot B0 + i of the step
def inner (i : ℕ) : Pat := stem ++ (B0 ++ L0 (slot B0) ++ [nodeRow (slot B0 + i) (slot (B0 ++ L0 (slot B0)))])
#eval (L0 (slot B0)).length
#eval (List.range 9).map fun i => (i, kind (Raw.case (inner i)), OmegaLinedSeeds.patternSyntax (inner i), ((rawStep (inner i) 0).map List.length), ((rawStep (inner i) 1).map List.length))
-- pointer before the base start (into the base)
def before (i : ℕ) : Pat := stem ++ (B0 ++ L0 (slot B0) ++ [nodeRow (4 + i) (slot (B0 ++ L0 (slot B0)))])
#eval B0.length
#eval (List.range 8).map fun i => (i, kind (Raw.case (before i)), OmegaLinedSeeds.patternSyntax (before i), ((rawStep (before i) 0).map List.length))
#eval (nodeRow 7 20, M0.getLast?)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
