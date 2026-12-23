import FastWalk
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Walk
partial def grow (L cap : ℕ) (seen : Std.HashSet Pat) (todo : Array Pat) (i : ℕ) : Array Pat :=
  if h : i < todo.size then if todo.size > cap then todo else
    let P := todo[i]
    let new := ((List.range 3).filterMap fun m => (RawCallOrder.rawStep P m).map fun Q => Q.take L) ++ (if P.length > 4 then [P.dropLast] else [])
    let r := new.foldl (fun (a : Std.HashSet Pat × Array Pat) Q => if Q.length < 4 || a.1.contains Q then a else (a.1.insert Q,a.2.push Q)) (seen,todo)
    grow L cap r.1 r.2 (i+1)
  else todo
def main' : IO Unit := do
  let xs : List Pat := (grow 10 3000 {} #[(famF 1).take 10] 0).toList
  for l in [4,5,6,7,8,9,10] do
    let ys := xs.filter fun X => X.length = l
    let c : List (Option (List Step) × ℕ) := ys.map fun (X : Pat) => (navC 400 (famF (rootG X X.length 0)) X)
    let nx : List ℕ := ys.map fun X => (Shape.next X).length
    IO.println s!"{l} rows: {ys.length} tapes, found {(c.filter fun r => r.1.isSome).length}, most steps {(c.map fun r => r.2).foldl max 0}, bound {2*(l+3)^3+2}, size of next {nx.foldl max 0}"
#eval main'
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
