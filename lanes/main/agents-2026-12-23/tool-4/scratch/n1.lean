import LogicUnity.CrossRepo.RoadCrossRootToolMain
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def tm (s : String) (f : Unit → Bool) : IO Unit := do
  let a ← IO.monoMsNow
  let b ← IO.lazyPure f
  IO.println s!"{s}: {b} {(← IO.monoMsNow) - a} ms"; (← IO.getStdout).flush
def main (_ : List String) : IO Unit := do
  for f in [2,4,6,8,10,12,14,16,20] do
    tm s!"leafN pb {f}" fun _ => (leafN f (newT.drop 3)).isSome
    tm s!"blkNm {f}" fun _ => (blkNm tabS f 16 (newT.drop 3)).isSome
    tm s!"nameCl {f}" fun _ => (nameCl tabS f newT).isSome
