import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefix
import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 1000000

def longerRead : R := ([5,6,8,10,12,13],3)
def firstOrdinary : R := ([3,4,10,12,13],2)

private theorem pulse (b : Bool) :
    let W := control b
    let d := if b then 4 else 3
    copied (W++[longerRead])=some (W++[firstOrdinary]++[nodeRow d 13]) ∧
    names (W++[firstOrdinary]) firstOrdinary=[7,8] ∧
    finish (W++[firstOrdinary])=W++built ∧
    M (W++[longerRead])=some (W++built++[nodeRow d 15]) ∧
    W++built<+:W++built++[nodeRow d 15] := by
  intro W d
  have v : Valid (W++[longerRead]) := by cases b <;> exact valid_iff_syntax.mpr (by decide)
  have cp : copied (W++[longerRead])=some (W++[firstOrdinary]++[nodeRow d 13]) := by
    cases b <;> decide
  have full := copied_valid v cp
  have part : Valid (W++[firstOrdinary]) := by
    cases b <;> exact valid_iff_syntax.mpr (by decide)
  have old : Stable W := (actual_packet_seam b).2.1
  have first : finish (W++[firstOrdinary])=W++built := by cases b <;> decide
  have tailEq : finish (W++[firstOrdinary]++[nodeRow d 13])=W++built++[nodeRow d 15] := by
    cases b <;> decide
  have pre := finish_prefix_of_stable_head old part full
  rw [first,tailEq] at pre
  exact ⟨cp,by cases b <;> decide,first,((finish_copy v cp).1).trans (congrArg some tailEq),pre⟩

/-- Two literal M calls generate the same nonempty packet
from the first donor, while writing different later rows.
The entire packet, not just its first face, is preserved. -/
theorem actual_nonempty_packet_before_mismatch :
    names (control false++[firstOrdinary]) firstOrdinary=[7,8] ∧
    names (control true++[firstOrdinary]) firstOrdinary=[7,8] ∧
    M (control false++[longerRead])=some (control false++built++[nodeRow 3 15]) ∧
    M (control true++[longerRead])=some (control true++built++[nodeRow 4 15]) ∧
    control false++built<+:control false++built++[nodeRow 3 15] ∧
    control true++built<+:control true++built++[nodeRow 4 15] :=
  ⟨(pulse false).2.1,(pulse true).2.1,(pulse false).2.2.2.1,(pulse true).2.2.2.1,
    (pulse false).2.2.2.2,(pulse true).2.2.2.2⟩

#print axioms actual_nonempty_packet_before_mismatch
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
