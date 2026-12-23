import MainMeasNfEx
open LogicUnity.CrossRepo.MainMeasNf LogicUnity.CrossRepo.MainMeasNf.Ex
open LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasPat
def tm {α} (n : String) (f : Unit → α) (g : α → String) : IO Unit := do
  let a ← IO.monoMsNow; let s := g (f ()); IO.print s; let b ← IO.monoMsNow; IO.println s!"  {n} {b-a} ms"
#eval tm "words" (fun _ => wrds m8) fun x => toString x.length
#eval tm "cand" (fun _ => cand m8) fun x => toString x.length
#eval tm "direct" (fun _ => sh m8) id
#eval tm "stage" (fun _ => (stage m8 7).length) toString
#eval tm "full" (fun _ => good m8) toString
