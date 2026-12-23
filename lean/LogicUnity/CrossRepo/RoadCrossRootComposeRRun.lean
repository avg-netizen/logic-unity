import LogicUnity.CrossRepo.RoadCrossRootComposeRName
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

/-- The same two tapes in the other order. -/
def absTape : Pat := inflate (stem++product rootZero rootZero) ((stem++factorRows).drop 2)
/-- A literal product ω·ε₀. -/
def litTape : Pat := stem++product atomRows rootZero

theorem c_is : nameC 24 (stem++factorRows) = some (0,[.cut 8]) := by decide +kernel
theorem lit_name : (nameC 12 litTape).isSome = true := by decide +kernel
/-- ε₀² + C and C get the same name. -/
theorem abs_name : nameC 24 absTape = some (0,[.cut 8]) := by decide +kernel
/-- The literal product ω·ε₀ and ε₀ get equal names. -/
theorem lit_eq : ((nameC 12 litTape).bind fun i => (nameC 12 (stem++rootZero)).map fun j =>
    cmpE epsStep i j) = some .eq := by decide +kernel
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.c_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.lit_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.abs_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.lit_eq
