import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-! The valid tapes over the stem with linked rows (argument n: with n rows), one in each line. -/
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.Lanes.AstraA2 LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc RawStableFrontier LogicUnity.CrossRepo.RoadCrossRoot.Compose
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def ext (all : Bool) (P : T) : List T := ((rowsAt (P.length+1)).filter fun r => all || formOK r).map fun r => P ++ [r]
def sh (P : T) : String := String.join (P.map fun (r : List ℕ × ℕ) => "(" ++ ",".intercalate (r.1.map toString) ++ s!")/{r.2}")
def _root_.main (a : List String) : IO Unit := do
  let s := a.getD 0 "7"
  let all := s.startsWith "a"
  let n := (s.replace "a" "").toNat!
  let mut l : List T := [if all then base else st]
  for _ in List.range (n-l.head!.length) do l := l.flatMap (ext all)
  for P in l do IO.println (sh P)
