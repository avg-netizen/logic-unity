import LogicUnity.CrossRepo.RoadCrossRootWqoFprog
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam
def tm (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s}: {r}"
  let b ← IO.monoMsNow
  IO.println s!"  {b-a} ms"
  (← IO.getStdout).flush
#eval tm "topN 0" fun _ => reprStr (topN 0).1.1
#eval tm "zetN" fun _ => reprStr zetN.1.1
#eval tm "powW 1" fun _ => reprStr (powW 1).1.1
#eval tm "parts powW 1" fun _ => reprStr (powW 1).parts.length
#eval tm "omW" fun _ => reprStr omW.1.1
#eval tm "topN 0 *w" fun _ => reprStr (topN 0).mulW.1.1
#eval tm "parts topN 0" fun _ => reprStr (topN 0).parts.length
