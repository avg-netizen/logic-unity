import LogicUnity.CrossRepo.RoadCrossRootMainBenchFrlRaw
open LogicUnity.CrossRepo.MainMeasFrl LogicUnity.CrossRepo.MainMeasPrd LogicUnity.CrossRepo.MainMeasPcl
/-- the closed set, and the names of its least copy; a letter ω^(ω^f) is shown as (seed, list of exponents of f) -/
def sh (v : List (Tx ℕ)) := let D := patF v; (hs (hulf v), (List.range D.1).map (nmF ℕ D), decide (CPf D))
def ka (i : ℕ) (l : List ℕ) : Tx ℕ := [[(some i, l)]]
#eval sh [ka 0 []]                              -- κ
#eval sh [ka 0 [], ka 0 [0]]                    -- κ, κ^ω
#eval sh [ka 0 [1,0]]                           -- κ^(ω^ω)^ω alone
#eval sh [ka 0 [], ka 1 []]                     -- two seeds
#eval sh [ka 0 [], ka 0 [1], [[(none,[0])]]]    -- κ, κ^(ω^ω), ω^ω
#eval sh [ka 0 [], ka 1 [], ka 1 [0]]           -- κ, κ', κ'^ω
