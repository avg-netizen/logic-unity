import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def stepStr : Step → String
  | .call i => s!".call {i}"
  | .cut k => s!".cut {k}"
def leastFuel (P : Pat) (hi : ℕ) : Option ℕ := (List.range hi).find? fun f => (transMixedR epsStep f P).isSome
def show2 (name : String) (p : Mixed) (hi : ℕ) : String :=
  let P := p.tape epsStep
  match leastFuel P hi with
  | none => s!"{name}: ok={p.ok} rows={P.length}: no result below fuel {hi}"
  | some f =>
    match transMixedR epsStep f P with
    | none => "?"
    | some (n,ms) => s!"{name}: ok={p.ok} rows={P.length} least fuel={f} root={n} steps={ms.length} same as moveWalk={decide (ms = moveWalk)} same as moveSeedWalk={decide (ms = moveSeedWalk)}\n  [{",".intercalate (ms.map stepStr)}]"
#eval IO.println (show2 "first" first 60)
#eval IO.println (show2 "letterSrc" letterSrc 60)
#eval IO.println (show2 "raise first" (.raise first) 60)
#eval IO.println (show2 "move first seed" (.move first .seed 0 Fin.elim0 []) 90)
#eval IO.println (show2 "move seed first" (.move .seed first 0 Fin.elim0 []) 90)
#eval IO.println (show2 "move first first" (.move first first 0 Fin.elim0 []) 120)
#eval IO.println (show2 "raise letterSrc" (.raise letterSrc) 90)
#eval IO.println (show2 "letter2" (.move .seed .seed 2 (fun _ => .seed) [0,1]) 90)
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
