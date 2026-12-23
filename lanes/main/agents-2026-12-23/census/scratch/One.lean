import LogicUnity.CrossRepo.RoadCrossRootOpsCount
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RawFrozenSuffixCopy LogicUnity.CrossRepo.RawIsolatedProduct
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
#eval do IO.println ((← IO.FS.readFile "/proc/self/status").drop 900)
set_option maxHeartbeats 0 in
theorem one : walk base 376 (base ++ [([1,3,4],1),([1,2,4,5],1)]) = true := by decide +kernel
#print axioms one
#eval do IO.println ((← IO.FS.readFile "/proc/self/status").drop 900)
