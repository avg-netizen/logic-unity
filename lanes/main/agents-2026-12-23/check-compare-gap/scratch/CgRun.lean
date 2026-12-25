import LogicUnity.CrossRepo.GeminiCrossRootCompareGap
/-! The programs run on the counterexample with budgets 0, 1; controls. -/
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.TrackA.Raw
#eval ("control: base with itself", [0,1,2,3].map fun f => cmpC tabS f base base)
#eval ("badC, budget 1", cmpC tabS 1 GeminiCrossRootCompareGap.badC GeminiCrossRootCompareGap.badC)
#eval ("control: selfT 0, budget 1", cmpC tabS 1 (selfT 0) (selfT 0))
#eval ("badC, budget 2", cmpC tabS 2 GeminiCrossRootCompareGap.badC GeminiCrossRootCompareGap.badC)
#eval ("control: selfT 0, budget 2", cmpC tabS 2 (selfT 0) (selfT 0))
