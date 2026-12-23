import CmG
/-!
# The composite translator evaluated by the kernel on raw tapes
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
/-- The same two tapes in the other order. -/
def absTape : Pat := inflate (stem++product rootZero rootZero) ((stem++factorRows).drop 2)
/-- The ω-pointer tape over C + ε₀. -/
def ptrTape : Pat := omegaPointer ((inflate (stem++factorRows) ((stem++rootZero).drop 2)).drop 2)
/-- A literal product ω·ε₀. -/
def litTape : Pat := stem++product atomRows rootZero

theorem lit_name : (nameC 12 litTape).isSome = true := by decide +kernel
theorem sum_name : (nameC 24 sumTape).isSome = true := by decide +kernel
theorem abs_name : nameC 24 absTape = nameC 24 (stem++factorRows) := by decide +kernel
theorem ptr_name : (nameC 24 ptrTape).isSome = true := by decide +kernel
/-- ω·ε₀ and ε₀ are recognised as equal, C + ε₀² lies between C and (C + ε₀)·ω. -/
theorem lit_eq : ((nameC 12 litTape).bind fun i => (nameC 12 (stem++rootZero)).map fun j =>
    cmpE epsStep i j) = some .eq := by decide +kernel
theorem sum_between : ((nameC 24 (stem++factorRows)).bind fun i => (nameC 24 sumTape).bind fun j =>
    (nameC 24 ptrTape).map fun k => (cmpE epsStep i j,cmpE epsStep j k)) = some (.lt,.lt) := by
  decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Compose
