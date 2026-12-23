import LogicUnity.CrossRepo.RoadCrossRootOpsCount
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RawFrozenSuffixCopy LogicUnity.CrossRepo.RawIsolatedProduct
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count

def a : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,3,4],1),([1,4,5],1),([1,4,5,6],1),([4,6,7],1),([1,7,8],1),([1,7,8,9],1),([1,9,10],1),([0,10,11],1),([0,10,11,12],1),([0,10,12,13],1),([10,13,14],1),([10,13,14,15],1),([13,15,16],1),([10,16,17],1),([10,16,17,18],1),([0,18,19],1),([0,18,19,20],1),([0,18,20,21],1),([0,21,22],1),([0,21,22,23],1),([0,23,24],1)]
def b : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,3,4],1),([1,4,5],1),([1,4,5,6],1),([4,6,7],1),([1,7,8],1),([1,7,8,9],1),([1,9,10],1),([0,10,11],1),([0,10,11,12],1),([0,10,12,13],1),([10,13,14],1),([10,13,14,15],1),([13,15,16],1),([10,16,17],1),([0,17,18],1),([0,17,18,19],1),([0,17,19,20],1),([17,20,21],1),([17,20,21,22],1),([20,22,23],1),([0,23,24],1),([0,23,24,25],1),([0,23,25,26],1),([23,26,27],1),([23,26,27,28],1),([0,28,29],1),([0,28,29,30],1),([28,30,31],1),([0,31,32],1),([0,31,32,33],1),([0,33,34],1),([33,34,35],1)]
set_option maxHeartbeats 0 in
theorem one : walk b 300 a = true := by decide +kernel
#eval do IO.println ((← IO.FS.readFile "/proc/self/status").drop 700)
