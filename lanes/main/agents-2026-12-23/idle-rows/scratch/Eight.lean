import LogicUnity.CrossRepo.RoadCrossRootTailTest
/-! A sample of the valid tapes over the stem with linked rows and 8 rows, by the proved test `inGT`. Argument: size of the sample. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Calc
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
/-- A row with five entries and step 2 before the last row. -/
def five (P : T) : Bool := P.dropLast.drop 3 |>.any fun r => r.2 == 2 && r.1.length == 5
def _root_.main (a : List String) : IO Unit := do
  let n := (a.getD 0 "300").toNat!
  let mut l : List T := [st]
  for _ in List.range 5 do l := l.flatMap ext
  let v := l.toArray
  IO.println s!"{v.size} tapes with 8 rows"
  let mut c : Std.HashMap String ℕ := {}
  let mut x : ℕ := 20261224
  for _ in List.range n do
    x := (x * 1103515245 + 12345) % 2147483648
    let P := v[(x / 64) % v.size]!
    let mut r : Option Bool := none
    let mut b := 0
    let t ← IO.monoMsNow
    for k in [3,4,5,6,7,8,9,10,12] do
      if r.isNone ∧ (← IO.monoMsNow) < t + 4000 then
        r := Tail.inGT k P
        b := k
    let u ← IO.monoMsNow
    let k := s!"OrdG {r}{if stableOK P then "" else ", unstable"}, row of five with step 2 before the last: {five P}"
    c := c.insert k (c.getD k 0 + 1)
    if r ≠ some true then IO.println s!"{k} | budget {b}, {u-t} ms | {cs P} | {sh P}"
    (← IO.getStdout).flush
  for x in c.toList do IO.println s!"{x.2}  {x.1}"
