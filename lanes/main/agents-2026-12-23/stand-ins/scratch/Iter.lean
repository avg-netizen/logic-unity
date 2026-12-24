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

partial def chain (n : ℕ) (P : T) : List T := if n = 0 ∨ P.length > 30 then [P] else match LogicUnity.CrossRepo.RoadCrossRoot.Compose.childOf P with | some Q => P :: chain (n-1) Q | none => [P]
def ask (P : T) : Option Bool := Id.run do
  let mut r : Option Bool := none
  for k in [4,6,8] do
    if r.isNone then r := OrdETest.inET k P
  return r
def _root_.main (_ : List String) : IO Unit := do
  let mut l : List T := [st]
  for _ in List.range 4 do l := l.flatMap ext
  let mut seen : List T := []
  for P in l do
    if ask P = some false ∨ (ask P = none ∧ OrdETest.inET 10 P = some false) then
      match lim 300 P with
      | none => pure ()
      | some Q =>
        if seen.contains Q then continue
        seen := Q :: seen
        let a := (Q.getLast?.getD ([],0)).1.getD 3 0
        let A := (Q.take (a-1)).drop 3
        let V := Q.dropLast.drop (a-1)
        IO.println s!"Q {sh Q}   base {A.length} seg {V.length}"
        for n in [1,2,3] do
          let I := st ++ Product.sequence A V n
          let c := chain 60 I
          let F := c.getLast?.getD []
          let dead := (List.range (I.length+1)).filter fun i => 3 < i && Raw.case (I.take i) == .del
          IO.println s!"  n={n} stable {stableOK I} dead {dead} | steps {c.length-1} | {if F.length ≤ 12 then toString (ask F) else "?"} | {cs F} | {sh F}"
        (← IO.getStdout).flush
