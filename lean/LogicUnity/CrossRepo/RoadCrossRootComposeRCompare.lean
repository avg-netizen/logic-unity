import LogicUnity.CrossRepo.RoadCrossRootComposeRName
/-!
# The composite translator compares raw tapes in the kernel
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
open Tm
open Alexander313.Carlson (coreBound)

/-- A literal product of two ε₀ blocks, attached above the tape of C. -/
def sumTape : Pat := inflate (stem++factorRows) ((stem++product rootZero rootZero).drop 2)
/-- The ω-pointer tape over C + ε₀. -/
def ptrTape : Pat := omegaPointer ((inflate (stem++factorRows) ((stem++rootZero).drop 2)).drop 2)

def sumWalk : CutAddr := (0,[.cut 9,.call 0,.cut 9,.call 0,.cut 9,.call 0,.cut 13,.call 0,.cut 13,
  .call 0,.call 0,.call 0,.call 0,.cut 13,.call 0,.cut 13,.call 0])
def ptrWalk : CutAddr := (0,[.cut 9,.call 0,.cut 9,.call 0,.cut 9])

theorem sum_is : nameC 24 sumTape = some sumWalk := by decide +kernel
theorem ptr_is : nameC 24 ptrTape = some ptrWalk := by decide +kernel
/-- C < C + ε₀² < (C + ε₀)·ω, on the names computed from the rows; `c_is` has the name of C. -/
theorem sum_between : cmpE epsStep (0,[.cut 8]) sumWalk = .lt ∧ cmpE epsStep sumWalk ptrWalk = .lt := by
  decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.sum_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.ptr_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.sum_between
