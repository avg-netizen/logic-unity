import LogicUnity.Lanes.AstraA8.HistoryEraseUnreferencedRoot
import LogicUnity.Lanes.AstraA8.HistoryPaddedFreshExample
import LogicUnity.Lanes.AstraA8.HistoryInvertPaddedCallerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
open Worlds.CleanMatchedDebtExample (tag)
set_option maxHeartbeats 1800000

/-- Root 7 is the old row's successor marker, but nobody
uses it as a proper reference or save. Executable
erasure reconstructs the actual smaller Fresh archive. -/
theorem erase_marker_only_root :
    fromEnd freshTape[5].1 1=7 ∧
    (∀ t∈freshTape++[freshActual],7∉olderRefs t) ∧
    eraseRoot freshTape 7=P₉ ∧
    projectedCaller (gapInsert 7) (eraseRoot freshTape 7).length freshActual=tag ∧
    RoleShadow (gapInsert 7) (eraseRoot freshTape 7) freshTape := by
  have avoid : ∀ t∈freshTape++[freshActual],7∉olderRefs t := by decide
  have v : Valid freshTape := valid_iff_syntax.mpr (by decide)
  exact ⟨by decide,avoid,by decide,by decide,
    erase_root_shadow v (by decide) (by decide) (fun t m=>avoid t (List.mem_append_left _ m))⟩

/-- Changing the fourth entry to a root address makes
it a real reference, so the erasure criterion rejects
it rather than masking a Fresh target. -/
theorem erase_rejects_live_target : 7∈olderRefs q₁ := by decide

#print axioms erase_marker_only_root
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
