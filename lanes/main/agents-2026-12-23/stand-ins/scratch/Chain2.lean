import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
/-! All valid tapes over the stem with linked rows, by the proved test `inET`. Arguments: rows, largest budget. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def lim : ℕ → T → Option T
  | 0, _ => none
  | n+1, P => match LogicUnity.CrossRepo.RoadCrossRoot.Compose.childOf P with | some Q => if Q.length > 60 then none else lim n Q | none => some P

def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"

partial def chain (n : ℕ) (P : T) : List T := if n = 0 ∨ P.length > 40 then [P] else match LogicUnity.CrossRepo.RoadCrossRoot.Compose.childOf P with | some Q => P :: chain (n-1) Q | none => [P]
def one' : List ℕ × ℕ := ([0,1,2,3,4,5],3)
def s5 : List ℕ × ℕ := ([3,4,5,6],1)
def d (j : ℕ) : List ℕ × ℕ := ([4,5,j,j+1],1)
def e (j : ℕ) : List ℕ × ℕ := ([3,5,j,j+1],1)
def _root_.main (_ : List String) : IO Unit := do
  for P in ([[one',s5,d 6],[one',s5,d 6,d 7],[one',s5,d 6,d 7,d 8],[one',s5,d 6,([0,1,2,3,7,8],3),d 8],[one',s5,e 6,s5,([0,1,2,5,6,7],3),e 7],
     [one',s5,d 6,([3,4,7,8],1)],[one',s5,e 6,([3,4,7,8],1)],[one',s5,([0,1,2,4,6,7],3),([3,5,7,8],1),([3,4,8,9],1)],
     [one',s5,([0,1,2,5,6,7],3),([3,5,7,8],1)],[one',s5,([0,1,2,5,6,7],3),([3,5,7,8],1),([3,5,8,9],1)],[one',s5,([0,1,2,5,6,7],3),e 7,([0,1,2,3,8,9],3),e 9]] : List T) do
    IO.println s!"{sh (st++P)}  stable {stableOK (st++P)}"
    for Q in chain 20 (st++P) do IO.println s!"    {cs Q} {sh Q}"
