import RoadMixedFastParse
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RoadMixedFast LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo
def p1 : Mixed := .move .seed .seed 1 (fun _ => .seed) [0]
def rt : ℕ → Mixed
  | 0 => .seed
  | n+1 => .move .seed (rt n) 0 Fin.elim0 []
def kd : ℕ → Mixed
  | 0 => .seed
  | n+1 => .move .seed .seed 1 (fun _ => kd n) [0]
def go (nm : String) (p : Mixed) (slow : Bool) : IO Unit := do
  let t := p.tape epsStep
  let l := t.length
  let a ← IO.monoMsNow
  let r := decodeFast (epsStep 5) t
  let ok := (r.1.map fun q => decide (q.tape epsStep = t)) == some true
  IO.println s!"{nm} rows {l} ok {ok} count {r.2}"
  let b ← IO.monoMsNow
  IO.println s!"  fast {b-a} ms"
  if slow then
    let a ← IO.monoMsNow
    let r := Mixed.Parse.decode (epsStep 5) t
    IO.println s!"  lib {r.isSome}"
    let b ← IO.monoMsNow
    IO.println s!"  library {b-a} ms"
#eval go "right 2" (rt 2) true
#eval go "right 4" (rt 4) true
#eval go "right 8" (rt 8) false
#eval go "kid 3" (kd 3) true
#eval go "kid 7" (kd 7) false
