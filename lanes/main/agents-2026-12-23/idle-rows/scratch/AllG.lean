import LogicUnity.CrossRepo.RoadCrossRootTailTest
/-! All valid tapes over the stem with linked rows, by the proved tests `inET` and `inGT`. Arguments: rows, largest budget. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawStableFrontier LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def ext (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => formOK r).map fun r => P ++ [r]
def sh (P : T) : String := " ".intercalate ((P.drop 3).map fun (r : List ℕ × ℕ) => ",".intercalate (r.1.map toString) ++ s!"/{r.2}")
def cs (P : T) : String := match Raw.case P with | .zero => "0" | .del => "2" | .successor => "3" | .M => "5" | .limit => "4"
def _root_.main (a : List String) : IO Unit := do
  let n := (a.getD 0 "7").toNat!
  let mut l : List T := [st]
  for _ in List.range (n-3) do l := l.flatMap ext
  let mut c : Std.HashMap String ℕ := {}
  for P in l do
    let old := OrdETest.inET 10 P
    let mut r : Option Bool := none
    let mut b := 0
    let t ← IO.monoMsNow
    for k in [3,4,5,6,7,8,9,10,12] do
      if r.isNone ∧ (← IO.monoMsNow) < t + 4000 then
        r := Tail.inGT k P
        b := k
    let u ← IO.monoMsNow
    let k := s!"OrdE {old}, OrdG {r}{if stableOK P then "" else ", unstable"}"
    c := c.insert k (c.getD k 0 + 1)
    if old ≠ some true then IO.println s!"{k} | budget {b}, {u-t} ms | {cs P} | {sh P}"
    (← IO.getStdout).flush
  IO.println s!"{n} rows, {l.length} tapes:"
  for x in c.toList do IO.println s!"{x.2}  {x.1}"
