import LogicUnity.CrossRepo.RoadCrossRootWqoFive
import LogicUnity.CrossRepo.RoadCrossRootWqoFit
import LogicUnity.CrossRepo.RoadCrossRootBasesExactFive
import LogicUnity.CrossRepo.RoadCrossRootBasesTame
import PlainRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainRoot
example : harm = harmR := rfl
example : six = limR := rfl
example : five 3 = rootF 3 := rfl
example : five 4 = rootF 4 := rfl
example : (five 3).dropLast = headF := rfl
#eval harmR
#eval decide (flatS 0 = flat 0 ∧ flatS 3 = flat 3)
open LogicUnity.CrossRepo
#check @RoadCrossRoot.rootAt
#check @BOPath.Primitive.raw
#check @BOPath.Primitive.walks
#check @BOPath.Primitive.paths
