import LogicUnity.CrossRepo.RoadCrossRootWqoEex
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
theorem a1 : Att coreOm := by simp [Att,coreOm,HeldS,Held]
theorem a2 : Att (pureD pointOm) := by simp [Att,pointOm,pureD,HeldS,Held]
#print axioms a1
#print axioms a2
