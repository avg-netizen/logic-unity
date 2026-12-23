import MainMeasExpComp
open LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasCalc
-- names: (none, l) = ω^(val l), (some i, l) = seed i · ω^(val l)
abbrev one : Nm ℕ := (none, [])
abbrev w (l : List ℕ) : Nm ℕ := (none, l)
abbrev sd (i : ℕ) (l : List ℕ) : Nm ℕ := (some i, l)
-- products: (ω² + 1)·ω = ω³, 0·ω = 0, (seed 0 · ω + 5)·ω^ω = seed 0 · ω^(1+ω) = seed 0 · ω^ω
#eval mulN 0 [w [0,0], one]
#eval mulN 0 ([] : Tm ℕ)
#eval mulN 1 [sd 0 [0], one, one]
-- the closure of (seed 0 · ω^ω + 1)
#eval clo [[sd 0 [1], one]]
-- the closure of seed 0 is closed (the test looks at all pairs of facts and is slow on larger ones); number of facts for the closure above with j < 2:
#eval decide (IsFull (tyN 0 [[sd 0 []]]))
#eval (tyN 2 [[sd 0 [1], one]]).2.length
-- the pattern p < x, x = a + b with the order open: built, but not closed
def openD : Dat := (4, [((4,0,0,0),true),((4,1,1,1),true),((4,2,2,2),true),((3,0,0,0),false),((0,0,3,0),true),((1,1,2,3),true)])
#eval stage openD 4
#eval decide (IsFull openD)
-- candidates with small exponents: all copies of openD with p, a, b among 1, ω, ω²; the minimal ones among them
def small : List (Nm ℕ) := [w [], w [0], w [0,0]]
def cands : List (List (Tm ℕ)) := small.flatMap fun p => small.flatMap fun a => small.map fun b => [[p],[a],[b],[a,b]]
def copies := cands.filter fun v => decide (IsCp openD v)
#eval copies.length
#eval copies.filter fun v => decide (∀ u ∈ copies, Le 4 u v → Le 4 v u)
-- the pointwise minimum of two copies of a closed pattern is no copy: a > b indecomposable, c = a + b
def sumD : Dat := (3, [((4,0,0,0),true),((4,1,1,1),true),((0,0,1,0),false),((0,1,0,0),true),((1,0,1,2),true)])
def p5 : Nm ℕ := w [0,0,0,0,0]
def c1 : List (Tm ℕ) := [[p5],[one],[p5,one]]
def c2 : List (Tm ℕ) := [[w [0,0,0]],[w [0,0]],[w [0,0,0],w [0,0]]]
#eval decide (IsFull sumD)
#eval (decide (IsCp sumD c1), decide (IsCp sumD c2))
#eval decide (IsCp sumD [[w [0,0,0]],[one],[w [0,0,0],w [0,0]]])  -- pointwise minimum: false
#eval decide (IsCp sumD [[w [0,0,0]],[one],[w [0,0,0],one]])      -- minimum of a and b, then the sum: true
-- a closed pattern with x·ω = y false: a < b, both indecomposable, a·ω ≠ b, neither is 1
def noD : Dat := (2, [((4,0,0,0),true),((4,1,1,1),true),((0,0,1,0),true),((0,1,0,0),false),((0,0,0,0),false),((0,1,1,0),false),((3,0,0,0),false),((5,0,1,0),false)])
def ex5 : List (Nm ℕ) := (List.range 6).map fun k => w (List.replicate k 0)
def cp2 := (ex5.flatMap fun a => ex5.map fun b => [[a],[b]]).filter fun v => decide (IsCp noD v)
#eval decide (IsFull noD)
#eval cp2.filter fun v => decide (∀ u ∈ cp2, Le 2 v u)  -- ω, ω³
#eval bdN noD
