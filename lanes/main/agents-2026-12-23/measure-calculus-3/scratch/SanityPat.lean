import MainMeasPatProg
open LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasSum
abbrev N := LogicUnity.CrossRepo.MainMeasCalc.Nm ℕ
def k (m : ℕ) : List N := List.replicate m (none, [])
def s (i : ℕ) (l : List ℕ := []) : N := (some i, l)
def all (n : ℕ) : List Cd := ((List.range n).flatMap fun a => (List.range n).map fun b => (0, a, b, a)) ++
  ((List.range n).flatMap fun a => (List.range n).flatMap fun b => (List.range n).map fun c => (1, a, b, c)) ++
  ((List.range n).map fun a => (2, a, a, a)) ++ ((List.range n).map fun a => (3, a, a, a))
/-- all facts of a tuple, signed -/
def diag (n : ℕ) (v : List (Tm ℕ)) : Dat := (n, (all n).map fun c => (c, decide (Test v c)))
def nats (n m : ℕ) : List (List (Tm ℕ)) := words ((List.range (m+1)).map k) n
def len (v : List (Tm ℕ)) := v.map List.length
-- three points: the minimal copies among natural numbers up to 8
#eval (minIn (nats 3 8) (diag 3 [k 2, k 3, k 7])).map len
-- positive facts only: y < x, u + v = x
#eval (minIn (nats 4 3) (4, [((0,0,1,0),true), ((1,2,3,1),true)])).map len
-- seeds: the facts of (seed 0, seed 1, seed 0 + seed 0, seed 1 + seed 0)
#eval (diag 4 [[s 0], [s 1], [s 0, s 0], [s 1, s 0]]).2.filter (·.2)
-- (seed 5·ω + 3, 4) and (ω + 2, 3)?
#eval decide (IsCopy (diag 2 [[s 5 [0], (none,[]), (none,[]), (none,[])], k 4]) [[(none,[0]), (none,[]), (none,[])], k 3])
#eval (rb 1, rb 2, rb 3, vb 0)
