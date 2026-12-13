import LogicUnity.Lanes.AstraA8.HistoryDormantArchiveMinimum
import LogicUnity.Lanes.AstraA8.HistoryLiveReceiptChargeExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open Wide

def dormantHeadAtFour : R := ([4,8,9,10,11,12],3)
def dormantAfterOwnerEight : R := ([5,9,10,11,12,13],3)

/-- The paid role 4 is found only when the actual
half-open old read contains owner 8 and the next
head is strictly above 4. -/
theorem archive_minimum_localizes_swapped_owner :
    Unbounded.archiveDormantGuard swapSaved {3} 7 (swapArchive 3) swapCall=true ∧
    Unbounded.archiveDormantGuard swapSaved {3} 7 (swapArchive 4) swapCall=false ∧
    Unbounded.archiveDormantWitness swapSaved {3} 7 (swapArchive 4) swapCall=some (4,nodeRow 4 8) ∧
    Unbounded.archiveDormantGuard swapSaved {3} 7 (swapArchive 4) dormantHeadAtFour=true ∧
    Unbounded.archiveDormantGuard swapSaved {3} 7 (swapArchive 4) dormantAfterOwnerEight=true := by
  exact ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms archive_minimum_localizes_swapped_owner
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
