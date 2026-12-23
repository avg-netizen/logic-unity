import MainMeasNfProg
open LogicUnity.CrossRepo.MainMeasNf LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat
abbrev T := Tm ℕ
def s (i : ℕ) (l : List ℕ := []) : Option ℕ × List ℕ := (some i, l)
def o (l : List ℕ := []) : Option ℕ × List ℕ := (none, l)
-- all facts of a closure: the least copy is the closure itself
def t1 (N : ℕ) (v : List T) : Bool := direct (tyN N v) == some ((clo v).map nrm)
#eval t1 1 [[o]]
#eval t1 1 [[s 0 [0], o]]
#eval t1 2 [[s 1 [1], s 0]]
-- keep only some facts: linear congruential choice; ind facts, order and sums are kept
def nx (r : ℕ) : ℕ := (r * 1103515245 + 12345) % 2147483648
def thin (D : Dat) (r : ℕ) (m : ℕ) : Dat := (D.1, (D.2.foldl (fun (p : ℕ × List (Cd × Bool)) f => let r := nx p.1
  (r, if (f.1.1 < 2 ∧ f.2 = true) ∨ f.1.1 = 4 ∨ (f.1.1 = 0) ∨ (r / 65536) % m = 0 then f :: p.2 else p.2)) (r, [])).2)
def le (n : ℕ) (v w : List T) : Bool := (List.range n).all fun a => !cmp (nmA w a) (nmA v a)
/-- direct finds a tuple, and it lies below the copy v. -/
def okD (N : ℕ) (v : List T) (r m : ℕ) : Bool := let D := thin (tyN N v) r m
  match direct D with | none => false | some w => le D.1 w (clo v)
#eval t1 2 [[s 0, o [1], o]]
#eval (List.range 20).filter fun r => !okD 2 [[s 0 [1]], [o [0,0]]] r 6
#eval (List.range 20).filter fun r => !okD 2 [[s 1 [0]], [s 0, o]] r 9
#eval (List.range 12).filter fun r => !okD 3 [[o [2]], [o [1,1]], [o [2,1]]] r 5
#eval (List.range 12).filter fun r => !okD 3 [[s 2 [1]], [o [2]], [s 2 [0]], [s 3]] r 40
#eval (List.range 12).filter fun r => !okD 3 [[s 1 [1,0]], [o [2,0,0]], [s 1 [2]]] r 30
#eval (List.range 12).filter fun r => !okD 3 [[s 1 [1,0]], [o [2,0,0]], [s 1 [2]]] r 300
