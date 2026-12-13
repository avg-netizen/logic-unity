import LogicUnity.Lanes.AstraA8.HistoryCompletedArchiveFace
import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptOriginsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

def firstFaceQuery : R := ([9,12,13,14,15,16],3)
def secondFaceQuery : R := ([9,13,14,15,16,17],3)

/-- A literal packet opens routes [7,8]. The first
physical face can activate 7 but not 8. The second
face activates 8 without changing the ordinary
writer or the old archive. -/
theorem internal_packet_cuts_distinguish_dormant_reads :
    completionArchiveGuard completionOrdinary [firstOrdinary] [8] ∅ 9 0 1=true ∧
    completionArchiveGuard completionOrdinary [firstOrdinary] [8] ∅ 9 1 2=false ∧
    completionArchiveGuard completionOrdinary [firstOrdinary] [7] ∅ 9 0 1=false ∧
    Unbounded.archiveDormantGuard [8] ∅ 9 (finish completionOrdinary) firstFaceQuery=true ∧
    Unbounded.archiveDormantGuard [8] ∅ 9 (finish completionOrdinary) secondFaceQuery=false :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms internal_packet_cuts_distinguish_dormant_reads
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
