import MainMeasNfProg
open LogicUnity.CrossRepo.MainMeasNf LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat
abbrev T := Tm ℕ
def s (i : ℕ) (l : List ℕ := []) : Option ℕ × List ℕ := (some i, l)
def o (l : List ℕ := []) : Option ℕ × List ℕ := (none, l)
-- all facts of a closure: the least copy is the closure itself
def t1 (N : ℕ) (v : List T) : Bool := direct (tyN N v) == some ((clo v).map nrm)
-- keep only some facts: linear congruential choice; ind facts, order and sums are kept
def nx (r : ℕ) : ℕ := (r * 1103515245 + 12345) % 2147483648
def thin (D : Dat) (r : ℕ) (m : ℕ) : Dat := (D.1, (D.2.foldl (fun (p : ℕ × List (Cd × Bool)) f => let r := nx p.1
  (r, if (f.1.1 < 2 ∧ f.2 = true) ∨ f.1.1 = 4 ∨ (f.1.1 = 0) ∨ (r / 65536) % m = 0 then f :: p.2 else p.2)) (r, [])).2)
def le (n : ℕ) (v w : List T) : Bool := (List.range n).all fun a => !cmp (nmA w a) (nmA v a)
def t2 (N : ℕ) (v : List T) (r m : ℕ) : Bool × Bool := let D := thin (tyN N v) r m
  match direct D with | none => (decide (IsFull D), false) | some w => (true, le D.1 w (clo v))

def D1 : Dat := tyN 2 [[s 1 [1], s 0]]
#eval (D1.1, D1.2.length)
#eval (direct D1).isSome
def D2 : Dat := thin (tyN 2 [[s 0 [1]], [o [0,0]]]) 1 6
#eval (D2.1, D2.2.length)
#eval dta D2 (wrds D2)
def okD (D : Dat) (v : List T) : Bool × Bool := match direct D with | none => (false, false) | some w => (true, le D.1 w (clo v))
#eval okD D2 [[s 0 [1]], [o [0,0]]]
#eval (List.range 6).map fun r => okD (thin (tyN 2 [[s 0 [1]], [o [0,0]]]) r 6) [[s 0 [1]], [o [0,0]]]
