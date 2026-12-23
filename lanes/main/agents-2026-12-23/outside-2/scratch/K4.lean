import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
set_option profiler true
set_option profiler.threshold 1000
example : holds 8 3 (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,2,3,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([0,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],3)]) = true := by decide +kernel
example : holds 8 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,4,5,6],2)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,4,5,6],2)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],2)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)]) = true := by decide +kernel
example : holds 10 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,4,5,6],2)]) = true := by decide +kernel
example : holds 12 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,5,6],1)]) = true := by decide +kernel
example : holds 12 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,5,6],1)]) = true := by decide +kernel
example : holds 14 3 (base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([0,1,4,5,6],2)]) = true := by decide +kernel
example : holds 17 3 (base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)]) = true := by decide +kernel
example : holds 17 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],2)]) = true := by decide +kernel
example : holds 17 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)]) = true := by decide +kernel
example : holds 17 3 (base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([2,3,5,6],1)]) = true := by decide +kernel
example : holds 17 3 (base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,3,5,6],2)]) = true := by decide +kernel
