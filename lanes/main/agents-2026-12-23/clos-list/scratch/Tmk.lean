import LogicUnity.CrossRepo.RoadCrossRootMainBenchClosSub
open LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasPat
def mk (j : ℕ) : Tm ℕ := [(none, [j])]
#eval hs [mk 0]
#eval hs [mk 1]
#eval decide (typN (hs [mk 0]) = typN (hs [mk 1]))
set_option maxRecDepth 100000
theorem a0 : hs [mk 0] = [[], [(none,[])], [(none,[0])]] := by decide +kernel
theorem a1 : hs [mk 1] = [[], [(none,[])], [(none,[1])]] := by decide +kernel
theorem b : typN [[], [(none,[])], [(none,[0])]] = typN [[], [(none,[])], [(none,[1])]] := by decide +kernel
