import LogicUnity.Lanes.AstraA8.HistoryCompletedArchiveWindow
import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptOriginsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

def windowQuery : R := ([4,15,16,17,18,19],3)

def windowBefore : Pat := [firstOrdinary]
def windowMid : Pat := [nodeRow 3 13]
def windowAfter : Pat := [nodeRow 8 14]
def windowEntire : Pat := finish ((completionArchive++(windowBefore++windowMid))++windowAfter)

/-- Field 3 occurs both before and inside the selected
completed window, so prefix-set subtraction loses it.
Field 8 occurs both before and after, but not inside. -/
theorem middle_window_keeps_repeated_occurrences :
    spanRows windowEntire windowQuery=[nodeRow 3 15] ∧
    Unbounded.archiveDormantGuard [3] ∅ 4 windowEntire windowQuery=false ∧
    Unbounded.archiveDormantGuard [8] ∅ 9 windowEntire windowQuery=true ∧
    3∈built[0].1 ∧ 8∈built[1].1 ∧
    (windowEntire.getD 15 ([],0)).1.contains 8=true :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms middle_window_keeps_repeated_occurrences
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
