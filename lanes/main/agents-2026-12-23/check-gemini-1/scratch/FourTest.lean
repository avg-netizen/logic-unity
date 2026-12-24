import FourOwn
namespace CheckFour
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
/-! Tests by `runRk`: tapes with 3, 4, 5 rows; for a limit tape the first calls. -/
open Unst
def want (P : Pat) : ℕ := if Raw.case P = .successor then 1 else 0
def test (P : Pat) : Bool := if Raw.case P = .limit then (List.range 3).all fun m => (rawStep P m).any fun Q => runRk 200 Q == some 0 else runRk 200 P == some (want P)
/-- 0: as predicted; 1: no answer within the budget; 2: another answer. -/
def res (n : ℕ) (P : Pat) : ℕ :=
  let one (Q : Pat) (w : ℕ) : ℕ := match runRk n Q with | none => 1 | some r => if r = w then 0 else 2
  if Raw.case P = .limit then ((List.range 3).map fun m => ((rawStep P m).map fun Q => one Q 0).getD 1).foldl max 0 else one P (want P)
def cnt (n : ℕ) (L : List Pat) : List ℕ := let L := L.filter fun P => decide (Low P)
  let R := L.map (res n)
  [L.length,(R.filter (· == 0)).length,(R.filter (· == 1)).length,(R.filter (· == 2)).length,(L.filter fun P => decide (Raw.case P = .successor)).length,(L.filter fun P => decide (Raw.case P = .limit)).length]
/-- Every 40th tape with five rows. -/
def some5 : List Pat := ((Count.tapes 3).zipIdx.filter fun q => q.2 % 40 == 7).map (·.1)
#eval (cnt 200 (Count.tapes 1), cnt 200 (Count.tapes 2), (Count.tapes 3).length, some5.length)
#eval ((Count.tapes 2).filter fun P => decide (Low P) && res 200 P != 0).map fun P => P.drop 2
#eval Count.out4.map fun P => (List.range 3).map fun m => (rawStep P m).bind (runRk 400)
#eval cnt 100 some5
end CheckFour
