import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed
open LogicUnity LogicUnity.CrossRepo LogicUnity.TrackA.Raw
open BOPath.Above.Product (stem)
open BOPath.Above BOPath.Above.Product
def stp (n : ℕ) : List ℕ := if n % 2 = 1 then [(n-1)/2] else if n = 4 then [1] else [n/2, n/2-1]
def rws (i : ℕ) : Pat := ((List.range i).sublists.filter (· ≠ [])).flatMap fun s => (stp (s.length+2)).map fun l => (s ++ [i,i+1], l)
#print base
#print stem
#eval (rws 4).filter fun r => RoadCrossRoot.Calc.recognized epsStep (stem ++ [r])
#eval ((rws 4).flatMap fun r => (rws 5).filterMap fun s => if RoadCrossRoot.Calc.recognized epsStep (stem ++ [r,s]) then some [r,s] else none)
