import LogicUnity.CrossRepo.RoadCrossRootOrdETest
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

def ask (P : T) : Option Bool := Id.run do
  let mut r : Option Bool := none
  for k in [4,5,6,7,8,9,10,11,12] do
    if r.isNone then r := OrdETest.inET k P
  return r
def _root_.main (_ : List String) : IO Unit := do
  let mut l : List T := [st]
  for _ in List.range 4 do l := l.flatMap ext
  let mut m : List (T × List T) := []
  for P in l do
    if ask P = some false then
      match lim 300 P with
      | none => IO.println s!"no limit tape: {sh P}"
      | some Q => m := if m.any (·.1 = Q) then m.map fun x => if x.1 = Q then (Q,x.2 ++ [P]) else x else m ++ [(Q,[P])]
  IO.println s!"{m.length} first limit tapes"
  for (Q,ps) in m do
    IO.println s!"L {cs Q} {Q.length} rows{if stableOK Q then "" else " UNSTABLE"} test {if Q.length < 12 then ask Q else none}: {sh Q}"
    for P in ps do IO.println s!"      {if stableOK P then " " else "u"} {sh P}"
