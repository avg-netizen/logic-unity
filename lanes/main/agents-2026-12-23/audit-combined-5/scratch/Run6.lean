import LogicUnity.CrossRepo.RoadCrossRootMainOrdParMain

/-! The test `IsCp` and the order `Le` of the library, run on a small set of names in place of the search space `cnd`, which is far too large. The result is right if all
minimal solutions have names in the small set; this is checked by hand. -/

open LogicUnity.CrossRepo.OrdSys LogicUnity.CrossRepo.OrdPar LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasSum (nrm Tm)
open LogicUnity.CrossRepo.MainMeasCalc (Nm)

/-- Names in normal form with at most k of the given terms. -/
def small (T : List (Nm ℕ)) (k : ℕ) : List (Tm ℕ) := (upto T k).filter fun L => nrm L == L
def minsIn (C : List (Tm ℕ)) (D : Dat) : List (List (Tm ℕ)) :=
  let G := (words C D.1).filter fun v => decide (IsCp D v)
  G.filter fun v => G.all fun w => decide (Le D.1 w v → Le D.1 v w)

/-- 1, ω, ω², ω^ω, κ₀, κ₀·ω, κ₁. -/
def T0 : List (Nm ℕ) := [(none, []), (none, [0]), (none, [0,0]), (none, [1])]
def T1 : List (Nm ℕ) := [(none, []), (none, [0]), (some 0, []), (some 0, [0]), (some 1, [])]

-- x ≠ 0, x + y = y
#eval minsIn (small T0 2) (dat [(.add 0 0 0, false), (.add 0 1 1, true)])
-- x + y ≠ y + x, as x + y = z, not y + x = z
#eval minsIn (small [(none, []), (none, [0])] 3) (dat [(.add 0 1 2, true), (.add 1 0 2, false)])
-- x < z < x·ω = y
#eval minsIn (small [(none, []), (none, [0]), (none, [0,0])] 2) (dat [(.mul 0 0 1, true), (.lt 0 2, true), (.lt 2 1, true)])
-- parameters: α < y
#eval minsIn (small T1 2) (datP 1 [(.lt 0 1, true)])
-- α + y = y
#eval minsIn (small T1 2) (datP 1 [(.add 0 1 1, true)])
-- y + z = α
#eval minsIn (small T1 1) (datP 1 [(.add 1 2 0, true)])
-- y·ω = α
#eval minsIn (small T1 2) (datP 1 [(.mul 0 1 0, true)])
-- two parameters: α₀ + y = α₁ ; α₁ + y ≠ y + α₁ and y not 0 is seen in the next line
#eval minsIn (small T1 2) (datP 2 [(.add 0 2 1, true)])
-- α₀ < y, y + α₁ ≠ α₁
#eval minsIn (small T1 2) (datP 2 [(.lt 0 2, true), (.add 2 1 1, false)])
