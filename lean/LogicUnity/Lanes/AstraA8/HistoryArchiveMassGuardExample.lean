import LogicUnity.Lanes.AstraA8.HistoryArchiveMassGuard
import LogicUnity.Lanes.AstraA8.HistoryDormantArchiveMinimumExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient

/-- Counting a candidate old head 3, the selected
receipt 4 is a forward role, not a dormant rewind.
The complete guard reports it only when it is
archive-only, not when also carried by the tile. -/
theorem complete_guard_detects_forward_archive_only_role :
    Unbounded.archiveDormantGuard swapSaved ∅ 3 (swapArchive 4) swapCall=true ∧
    Unbounded.archiveMassGuard swapSaved ∅ (swapArchive 4) [] swapCall=false ∧
    Unbounded.archiveMassWitness swapSaved ∅ (swapArchive 4) [] swapCall=some (4,nodeRow 4 8) ∧
    Unbounded.archiveMassGuard swapSaved ∅ (swapArchive 4) [nodeRow 4 11] swapCall=true ∧
    Unbounded.archiveMassWitness swapSaved ∅ (swapArchive 4) [nodeRow 4 11] swapCall=none :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms complete_guard_detects_forward_archive_only_role
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
