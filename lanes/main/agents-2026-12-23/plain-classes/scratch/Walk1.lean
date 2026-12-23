import LogicUnity.CrossRepo.RoadCrossRootFastWalk
import Std.Data.HashSet
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Walk
partial def grow (L cap : ℕ) (seen : Std.HashSet Pat) (todo : Array Pat) (i : ℕ) : Array Pat :=
  if h : i < todo.size then if todo.size > cap then todo else
    let P := todo[i]
    let new := ((List.range 3).filterMap fun m => (RawCallOrder.rawStep P m).map fun Q => Q.take L) ++ (if P.length > 4 then [P.dropLast] else [])
    let r := new.foldl (fun (a : Std.HashSet Pat × Array Pat) Q => if Q.length < 4 || a.1.contains Q then a else (a.1.insert Q,a.2.push Q)) (seen,todo)
    grow L cap r.1 r.2 (i+1)
  else todo
def go : IO Unit := do
  for root in [1,2] do
    let xs : List Pat := (grow 10 3000 {} #[(famF root).take 10] 0).toList
    IO.println s!"root {root}: {xs.length} tapes"
    for l in [4,5,6,7,8,9,10] do
      let ys := xs.filter fun X => X.length = l
      let c := ys.map fun (X : Pat) => (navC 400 (famF 2) X)
      IO.println s!"{l} rows: {ys.length} tapes, navigator from root 2: found {(c.filter fun r => r.1.isSome).length}, most steps {(c.map fun r => r.2).foldl max 0}"
      if l ≤ 8 then
        let d := ys.map fun X => match endF 400 X with
          | some i => (digC (i.1+1) 400 i)
          | none => (none,0)
        IO.println s!"   descent: ended {(d.filter fun r => r.1.isSome).length}, most steps {(d.map fun r => r.2).foldl max 0}"
#eval go
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms navC_eq
#print axioms navC_list
#print axioms dloopC_eq
#print axioms near_state
#print axioms dloopC_list
#print axioms pickT_le
#print axioms dstep_enough
#print axioms digC_steps
#print axioms pathW_calls
#print axioms Shape.cone_lawful
#print axioms Shape.row_mk
#print axioms Shape.copy_good
#print axioms Shape.open_good
#print axioms Shape.step_KF
#print axioms Shape.step_F
#print axioms Shape.step_S
#print axioms Shape.step_V
#print axioms Shape.step_K
#print axioms Shape.next_length
#print axioms Shape.next2_length
#print axioms Shape.mem_next2
#print axioms Shape.famF_tape
