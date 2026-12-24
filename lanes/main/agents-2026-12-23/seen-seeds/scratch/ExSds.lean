import LogicUnity.CrossRepo.RoadCrossRootMainBenchSdsSub
open LogicUnity.CrossRepo.MainMeasSds LogicUnity.CrossRepo.MainMeasFrl LogicUnity.CrossRepo.MainMeasPrd
/-- number of points, number of seeds, is it a pattern, the names of the least copy with "same seed", and without -/
def sh (v : List (Tx ℕ)) := (((patS v).1, nS (patS v), decide (CPs (patS v))), (List.range (patS v).1).map (nmS (patS v)), (List.range (patF v).1).map (nmF ℕ (patF v)))
-- κ_3^(ω^(ω^2)), κ_3^(ω^3), κ_8^(ω^ω)
#eval sh [[[(some 3, [2])]], [[(some 3, [0,0,0])]], [[(some 8, [1])]]]
-- κ_3, κ_8, κ_8^ω
#eval sh [[[(some 3, [])]], [[(some 8, [])]], [[(some 8, [0])]]]
-- κ_3^ω + κ_3·2
#eval sh [[[(some 3, [0])], [(some 3, [])], [(some 3, [])]]]
-- marks only: ω^(ω^2)
#eval sh [[[(none, [0,0])]]]
