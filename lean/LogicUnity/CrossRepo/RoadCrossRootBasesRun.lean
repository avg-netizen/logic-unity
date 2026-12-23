import LogicUnity.CrossRepo.RoadCrossRootBasesShift
/-!
# Runs of the composite translator at the derived base

`dBase` is the first derivative of the epsilon base; its enumeration is `deriv ε`. The translator runs in the
kernel from raw rows.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Tm OmegaLinedSeeds
open scoped Ordinal

def dBase : ℕ → Pat := upgrade epsStep
def dList : List (ℕ → Pat) := [dBase,epsStep]

theorem dBase_jump : Jumps dBase (deriv fun a => ε_ a) := epsilon_jump.derivative

theorem dList_ok : Supported dList := by
  intro S m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,dBase_jump⟩
  · rw [List.mem_singleton.mp m]; exact ⟨_,epsilon_jump⟩

/-- The first root of the chain over the derived base, 18 rows. -/
def dRoot : Pat := family dBase 0
/-- The same root plus ε₀, 22 rows. -/
def dSum : Pat := inflate dRoot ((stem++rootZero).drop 2)

def dSumWalk : CutAddr := (1,[.cut 19,.call 0,.cut 19,.call 0,.cut 19,.call 0,.cut 19,.call 0,
  .cut 19,.call 0,.cut 22])

theorem dRoot_is : nameB dBase dList 6 dRoot = some (1,[.cut 18]) := by decide +kernel
theorem dSum_is : nameB dBase dList 12 dSum = some dSumWalk := by decide +kernel

/-- C < root < root + ε₀, on names at the derived base. -/
theorem d_order : cmpE dBase (0,[.cut 8]) (1,[.cut 18]) = .lt ∧
    cmpE dBase (1,[.cut 18]) dSumWalk = .lt := by decide +kernel
theorem dC_is : nameB dBase dList 6 (stem++factorRows) = some (0,[.cut 8]) := by decide +kernel

/-- The name of the root denotes the ceiling of the derived enumeration. -/
theorem dRoot_rank : HasRankRaw dRoot (ceilingAt (deriv fun a => ε_ a)) ∧
    denotesE dBase (1,[.cut 18]) (ceilingAt (deriv fun a => ε_ a)) := by
  have r : HasRankRaw dRoot (ceilingAt (deriv fun a => ε_ a)) := (rootAt dBase_jump 0).2
  obtain ⟨_,x,s,d⟩ := nameB_sound dBase_jump dList_ok dRoot_is
  exact ⟨r,hasRankRaw_unique s r ▸ d⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dList_ok
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dRoot_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dSum_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dC_is
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.d_order
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.dRoot_rank
