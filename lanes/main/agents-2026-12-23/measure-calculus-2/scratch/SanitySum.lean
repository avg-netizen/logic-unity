import MainMeasSumComp
open LogicUnity.CrossRepo.MainMeasSum
def s (i : ℕ) (l : List ℕ := []) : LogicUnity.CrossRepo.MainMeasCalc.Nm ℕ := (some i, l)
def c (l : List ℕ := []) : LogicUnity.CrossRepo.MainMeasCalc.Nm ℕ := (none, l)
#eval nrm [s 0, s 1]            -- seed0 + seed1 = seed1
#eval nrm [s 1, s 0, c, s 0]    -- seed1 + seed0 + 1 + seed0 = seed1 + seed0·2
#eval nrm [s 0 [0,1], c [], c [0], c []]  -- 1 + ω = ω; seed·ω^(1+ω) = seed·ω^ω
#eval cmp [s 0, s 0] [s 0 [0]]  -- seed·2 < seed·ω
#eval cmp [s 0 [0]] [s 0, s 0]
#eval cmp [s 0 [5]] [s 1]       -- seed0·ω^(ω^5) < seed1
#eval cmp [c [3]] [s 0]
#eval cmp [s 0, s 1] [s 1]
