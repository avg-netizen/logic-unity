import LogicUnity.Lanes.AstraA8.HistorySharedPacketFaces
import LogicUnity.Lanes.AstraA8.HistoryUnsharedFaceAnchor
import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 1000000

def longerChain : Pat :=
  (control false).take 8++[nodeRow 8 9,nodeRow 9 10]++(control false).drop 10
def even2 : Pat := built.take 2
def shortChainOut : Pat := control false++built
def longChainOut : Pat := finish (longerChain++[firstOrdinary])

private theorem stableLong : Stable longerChain := by
  have v : Valid longerChain := valid_iff_syntax.mpr (by decide)
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable longerChain[j].1=true → Triv longerChain longerChain[j]
  intro awake
  have bounds := gap_bounds (v.rows j h) awake
  apply (RawStableCopy.triv_iff_predecessor v bounds.1 (by omega)).mpr
  have check : ∀ t∈longerChain,suitable t.1=true → predecessor longerChain (gapHi t)≤gapLo t := by decide
  exact check _ (List.getElem_mem _) awake

/-- The actual routes are [7,8] and [7,8,9]. The first two
even faces are identical, while the shorter packet ends
with its odd face and the longer one continues differently. -/
theorem actual_shared_even_packet_prefix :
    names (control false++[firstOrdinary]) firstOrdinary=[7,8] ∧
    names (longerChain++[firstOrdinary]) firstOrdinary=[7,8,9] ∧
    M (control false++[caller])=some shortChainOut ∧
    M (longerChain++[caller])=some longChainOut ∧
    control false++even2<+:shortChainOut ∧ longerChain++even2<+:longChainOut ∧
    shortChainOut.getD 13 ([],0)≠longChainOut.getD 13 ([],0) := by
  have v0 : Valid (control false++([]++[firstOrdinary])) := valid_iff_syntax.mpr (by decide)
  have v1 : Valid (longerChain++([]++[firstOrdinary])) := valid_iff_syntax.mpr (by decide)
  have p0 : Valid (control false++[]) := valid_iff_syntax.mpr (by decide)
  have p1 : Valid (longerChain++[]) := valid_iff_syntax.mpr (by decide)
  have s0 := (actual_packet_seam false).2.1
  have left := finish_prefix_inside_packet (m:=2) p0 v0 s0 (by decide)
  have right := finish_prefix_inside_packet (m:=2) p1 v1 stableLong (by decide)
  have shape0 :
      control false++sweep (control false++[]) ((control false).length+1) []
        ((compBlock firstOrdinary ((control false).length+1+([] : Pat).length)
          (names (control false++([]++[firstOrdinary])) firstOrdinary)).take 2)
      =control false++even2 := by decide
  have shape1 :
      longerChain++sweep (longerChain++[]) (longerChain.length+1) []
        ((compBlock firstOrdinary (longerChain.length+1+([] : Pat).length)
          (names (longerChain++([]++[firstOrdinary])) firstOrdinary)).take 2)
      =longerChain++even2 := by decide
  dsimp only at left right
  rw [shape0,show finish (control false++([]++[firstOrdinary]))=shortChainOut by decide] at left
  rw [shape1,show finish (longerChain++([]++[firstOrdinary]))=longChainOut by rfl] at right
  exact ⟨by decide,by decide,by decide,by decide,left,right,by decide⟩

/-- The next two actual rows differ, but both keep the
last shared name 8 as their lower cut and actual source.
The upper cuts diverge: 10 on the final odd face, 9 on
the additional even face. -/
theorem actual_unshared_face_uses_last_common_anchor :
    let u := shortChainOut.getD 13 ([],0)
    let v := longChainOut.getD 13 ([],0)
    src u=8 ∧ src v=8 ∧ cutLo u=8 ∧ cutLo v=8 ∧ cutHi u=10 ∧ cutHi v=9 := by
  intro u v
  have valid : Valid (control false++[firstOrdinary]) := valid_iff_syntax.mpr (by decide)
  have row : RowAt 12 firstOrdinary := rowAt_last valid
  have aa := packet_at_anchor (T:=[7,8]) (k:=2) row (by decide) (by decide) (by decide)
  have bb := packet_at_anchor (T:=[7,8,9]) (k:=2) row (by decide) (by decide) (by decide)
  have eu : u=(compBlock firstOrdinary 12 [7,8]).getD 2 ([],0) := by decide
  have ev : v=(compBlock firstOrdinary 12 [7,8,9]).getD 2 ([],0) := by decide
  have hu : 3≤hd u := by rw [eu,aa.1];decide
  have hv : 3≤hd v := by rw [ev,bb.1];decide
  have cu : cutLo u=8 := by rw [eu,aa.2];decide
  have cv : cutLo v=8 := by rw [ev,bb.2];decide
  exact ⟨by rw [src,if_neg (by omega),cu],by rw [src,if_neg (by omega),cv],cu,cv,by decide,by decide⟩

#print axioms actual_shared_even_packet_prefix
#print axioms actual_unshared_face_uses_last_common_anchor
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
