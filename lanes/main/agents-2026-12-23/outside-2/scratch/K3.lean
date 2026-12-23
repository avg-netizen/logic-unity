import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
def unst : List Pat := [
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([0,1,2,3,4,5,6],3)],
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([2,3,4,5,6],2)],
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([3,4,5,6],1)],
  base ++ [([0,1,2,3,4],2),([0,1,3,4,5],2),([4,5,6],1)],
  base ++ [([0,1,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([0,1,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([3,4,5,6],1)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([0,2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],3)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([1,2,3,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([2,3,4,5,6],2)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)],
  base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([1,3,4],1),([0,1,2,3,4,5],3),([1,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([0,1,3,5,6],2)],
  base ++ [([2,3,4],1),([0,1,2,3,4,5],3),([0,2,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,3,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,1,2,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([0,2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,4,5,6],3)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([1,2,3,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([2,3,4,5,6],2)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([3,5,6],1)],
  base ++ [([2,3,4],1),([0,1,3,4,5],2),([4,5,6],1)]]
example : holds 6 3 (unst.getD 0 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 1 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 2 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 3 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 4 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 5 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 6 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 7 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 8 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 9 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 10 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 11 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 12 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 13 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 14 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 15 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 16 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 17 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 18 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 19 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 20 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 21 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 22 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 23 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 24 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 25 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 26 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 27 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 28 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 29 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 30 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 31 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 32 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 33 []) = true := by decide +kernel
example : holds 6 3 (unst.getD 34 []) = true := by decide +kernel
example : stays 6 2 (completed (unst.getD 0 [])) = true := by decide +kernel
example : askB leafAS 6 (unst.getD 0 []) = some false := by decide +kernel
example : askB leafAS 6 (completed (unst.getD 0 [])) = some false := by decide +kernel
example : stableOK (completed (unst.getD 0 [])) = true := by decide +kernel
