import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfForm

/-!
# Examples for the direct program

Small patterns with the least copy that `direct` computes, checked by evaluation at each build (`#guard`; this is a computation, not a proof in the kernel).
`good D` says that D is decomposed (`fullB_iff`). The names are printed by `sh`: κ0, κ1, … are the seeds, and the terms are κi·ω^e and ω^e.
-/

namespace LogicUnity.CrossRepo.MainMeasNf.Ex
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

/-! ### Writing patterns and names -/

abbrev Fc := Cd × Bool
/-- x a < x b, x a + x b = x c, closed, 1, indecomposable, x a·ω^(ω^j) = x b; and their negations. -/
def lt (a b : ℕ) : Fc := ((0, a, b, a), true)
def ge (a b : ℕ) : Fc := ((0, a, b, a), false)
def sum (a b c : ℕ) : Fc := ((1, a, b, c), true)
def cl (a : ℕ) (s : Bool := true) : Fc := ((2, a, a, a), s)
def one (a : ℕ) (s : Bool := true) : Fc := ((3, a, a, a), s)
def ind (a : ℕ) : Fc := ((4, a, a, a), true)
def mul (j a b : ℕ) (s : Bool := true) : Fc := ((5+j, a, b, a), s)
/-- The points l are indecomposable and increase in this order. -/
def chain : List ℕ → List Fc
  | [] => []
  | a :: l => ind a :: l.flatMap (fun b => [lt a b, ge b a]) ++ chain l

/-- An exponent ω^k + …, equal powers put together. -/
def shE (l : List ℕ) : String :=
  let p (k n : ℕ) := match k, n with
    | 0, n => toString n
    | 1, 1 => "ω"
    | 1, n => s!"ω·{n}"
    | k, 1 => s!"ω^{k}"
    | k, n => s!"ω^{k}·{n}"
  "+".intercalate ((l.dedup).map fun k => p k (l.count k))

def shT (t : Nm ℕ) : String := match t with
  | (none, []) => "1"
  | (some i, []) => s!"κ{i}"
  | (none, [0]) => "ω"
  | (none, l) => s!"ω^({shE l})"
  | (some i, [0]) => s!"κ{i}·ω"
  | (some i, l) => s!"κ{i}·ω^({shE l})"

def shP (L : Tm ℕ) : String := if L = [] then "0" else " + ".intercalate (L.map shT)

/-- The result as text. -/
def sh (D : Dat) : String := match direct D with
  | none => "no copy"
  | some v => ", ".intercalate (v.map shP)

def good (D : Dat) : Bool := fullB D

/-! ### Order and sums -/

/-- One closed point that is not 0. -/
def e1 : Dat := (1, [ind 0, cl 0])
#guard good e1 && sh e1 == "1"

/-- The same, not 1. -/
def e2 : Dat := (1, [ind 0, cl 0, one 0 false])
#guard good e2 && sh e2 == "κ0"

/-- Three indecomposable points. -/
def e3 : Dat := (3, chain [0, 1, 2])
#guard good e3 && sh e3 == "1, ω, ω^(2)"

/-- The middle one closed, the last one closed. -/
def e4 : Dat := (4, chain [0, 1, 2, 3] ++ [cl 1, cl 3])
#guard good e4 && sh e4 == "1, κ0, κ0·ω, κ1"

/-- a < b, the sums b + a = c, c + c = d, a + b = b (a true fact), e + e = e. -/
def e5 : Dat := (5, chain [0, 1] ++ [sum 1 0 2, sum 2 2 3, sum 0 1 1, sum 4 4 4])
#guard good e5 && sh e5 == "1, ω, ω + 1, ω + ω + 1, 0"

/-- a < b and b + a = a has no copy. -/
def e6 : Dat := (2, chain [0, 1] ++ [sum 1 0 0])
#guard good e6 && sh e6 == "no copy"

/-! ### With the maps -/

/-- a·ω = b, b·ω^ω = c, c·ω^ω = d. -/
def m1 : Dat := (4, chain [0, 1, 2, 3] ++ [mul 0 0 1, mul 1 1 2, mul 1 2 3])
#guard good m1 && sh m1 == "1, ω, ω^(ω), ω^(ω·2)"

/-- a < b < a·ω: no copy. -/
def m2 : Dat := (3, chain [0, 1, 2] ++ [mul 0 0 2])
#guard good m2 && sh m2 == "no copy"

/-- a < b < a·ω^ω. -/
def m3 : Dat := (3, chain [0, 1, 2] ++ [mul 1 0 2])
#guard good m3 && sh m3 == "1, ω, ω^(ω)"

/-- The same with b closed: no copy. -/
def m4 : Dat := (3, chain [0, 1, 2] ++ [mul 1 0 2, cl 1])
#guard good m4 && sh m4 == "no copy"

/-- b·ω^ω = c and a·ω^ω ≠ c: a gap between a and b. Without looking ahead one would take b = ω. -/
def m5 : Dat := (3, chain [0, 1, 2] ++ [mul 1 1 2, mul 1 0 2 false])
#guard good m5 && sh m5 == "1, ω^(ω), ω^(ω·2)"

/-- The gap below c moves down to b: a < b < c < d < e, b·ω^ω = d, c·ω^(ω^2) = e, a·ω^(ω^2) ≠ e. -/
def m6 : Dat := (5, chain [0, 1, 2, 3, 4] ++ [mul 1 1 3, mul 2 2 4, mul 2 0 4 false])
#guard good m6 && sh m6 == "1, ω^(ω^2), ω^(ω^2+1), ω^(ω^2+ω), ω^(ω^2·2)"

/-- a·ω ≠ b, a·ω^ω ≠ b: the next value after the forbidden one. -/
def m7 : Dat := (2, chain [0, 1] ++ [mul 0 0 1 false, mul 1 0 1 false])
#guard good m7 && sh m7 == "1, ω^(2)"

/-- Seeds, maps and sums: 1 < a < b, a and b closed, b·ω^ω = c, c + b = d, d + a = e; the map at a sum: d·ω = f. -/
def m8 : Dat := (7, chain [0, 1, 2, 3, 6] ++ [one 0, cl 1, cl 2, mul 1 2 3, sum 3 2 4, sum 4 1 5, mul 0 5 6])
#guard good m8 && sh m8 == "1, κ0, κ1, κ1·ω^(ω), κ1·ω^(ω) + κ1, κ1·ω^(ω) + κ1 + κ0, κ1·ω^(ω+1)"

/-- a·ω^ω = b and a·ω^(ω^2) = b: no copy. -/
def m9 : Dat := (2, chain [0, 1] ++ [mul 1 0 1, mul 2 0 1])
#guard good m9 && sh m9 == "no copy"

/-! ### Finite orders, comparison, normal patterns -/

/-- The number of seeds of the least copy: m8 needs two, m6 none. -/
def fin (m : ℕ) (D : Dat) : Bool := match direct D with
  | none => false
  | some v => (List.range D.1).all fun a => cmp (nmA v a) [(some m, [])]
#guard !fin 1 m8 && fin 2 m8 && fin 0 m6 && !fin 5 m4

/-- ω^(ω) in m1, m3 and m5: the same point; it lies below κ0 in e2. -/
def eqN (D : Dat) (a : ℕ) (D' : Dat) (b : ℕ) : Bool := !cmpD D a D' b && !cmpD D' b D a
#guard eqN m1 2 m3 2 && eqN m3 2 m5 1 && cmpD m5 1 e2 0 && cmpD m1 2 m1 3 && !cmpD e2 0 m6 4

/-- Normal patterns: equal for equal points, and the value of a normal pattern is the point. -/
def value (D : Dat) : String := match direct D with
  | none => "no copy"
  | some v => shP (nmA v 0)
#guard decide (nform m1 2 = nform m3 2) && decide (nform m3 2 = nform m5 1) && decide (nform m1 2 ≠ nform m1 1)
#guard value (nform m1 2) == "ω^(ω)" && value (nform e5 2) == "ω + 1" && value (nform e4 2) == "κ0·ω"

end LogicUnity.CrossRepo.MainMeasNf.Ex
