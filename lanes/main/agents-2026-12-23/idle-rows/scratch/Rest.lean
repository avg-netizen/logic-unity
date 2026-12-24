import LogicUnity.CrossRepo.RoadCrossRootTailTest
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
abbrev T := LogicUnity.TrackA.Raw.Pat
def st : T := base ++ [([0,1,2,3,4],2)]
def _root_.main (a : List String) : IO Unit := do
  for U in ([[([0,1,2,3,4,5],3),([0,1,2,4,5,6],3),([3,4,5,6,7],2),([5,6,7,8],1)],[([0,1,2,3,4,5],3),([3,4,5,6],1),([3,5,6,7],1),([3,4,7,8],1)]] : List T) do
    for k in [4,6,8,10,12,14,16] do
      let t ← IO.monoMsNow
      let r := Tail.inGT k (st++U)
      IO.println s!"{k}: {r} "
      let u ← IO.monoMsNow
      IO.println s!"{u-t} ms"
      (← IO.getStdout).flush
      if r.isSome then break
