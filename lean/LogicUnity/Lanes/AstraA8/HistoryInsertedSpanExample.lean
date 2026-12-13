import LogicUnity.Lanes.AstraA8.HistoryInsertedSpan
import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefixExample
import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 1000000

def insertedOld := control false++[nodeRow 0 12]

private theorem stableInsertedOld : Stable insertedOld := by
  have v : Valid insertedOld := valid_iff_syntax.mpr (by decide)
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable insertedOld[j].1=true → Triv insertedOld insertedOld[j]
  intro awake
  have bound := gap_bounds (v.rows j h) awake
  apply (RawStableCopy.triv_iff_predecessor v bound.1 (by omega)).mpr
  have ok : ∀ t∈insertedOld,suitable t.1=true → predecessor insertedOld (gapHi t)≤gapLo t := by decide
  exact ok _ (List.getElem_mem _) awake

/-- The old read genuinely moves name 5 and opens a
three-face packet. Adding an intervening row leaves that
packet a single strict counterpart, not an affine/pop case. -/
theorem inserted_old_open_packet :
    let H := control false
    let K := insertedOld
    let f := insertShift H K
    let Y := K++built.map (mapRow f)
    act caller 5=10 ∧ H.length+1=K.length ∧
    M (K++[mapRow f caller])=some Y ∧
    ∃ D,Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++[caller]) ∧ Valid (H++D) ∧ Stable (H++D) := by
  intro H K f Y
  have v := (actual_packet_seam false).1
  have w : Valid (K++[]++[mapRow f caller]) := valid_iff_syntax.mpr (by decide)
  have cs : Raw.case (K++[]++[mapRow f caller])=.M := by decide
  have run : M (K++[mapRow f caller])=some Y := by decide
  have raw : StepR rawStep Y (K++[]++[mapRow f caller]) :=
    ⟨0,by rw [rawStep,cs];simpa only [List.append_nil,if_true] using run⟩
  refine ⟨by decide,by decide,run,?_⟩
  obtain ⟨D,e,g,vd,sd⟩ := inserted_old_M_counterpart
    (H:=H) (K:=K) (V:=[]) (by exact List.prefix_append ..)
    (valid_iff_syntax.mpr (by decide)) (by simpa using v) (actual_packet_seam false).2.1
    stableInsertedOld (by simpa only [List.map_nil] using w) (by decide) (by decide)
    (by simpa only [List.map_nil] using cs) (by simpa only [List.map_nil] using raw)
  exact ⟨D,e,by simpa only [List.append_nil] using g,vd,sd⟩

open Unbounded.Example (P₆)
open Worlds.CleanMatchedDebtExample (tag)
def lateRows : Pat := [nodeRow 0 7,nodeRow 0 8,nodeRow 0 9]
def insertedMiddle : Pat := P₆++[nodeRow 0 7]

/-- A genuine straddle copies one additional ordinary row.
The old-placement counterpart cannot be a single matching
span because its length is different, not merely renamed. -/
theorem actual_straddle_strictly_longer :
    let f := insertShift P₆ insertedMiddle
    let lhs := spanRows (P₆++lateRows) tag
    let rhs := spanRows (insertedMiddle++lateRows.map (mapRow f)) (mapRow f tag)
    rhs.length=lhs.length+1 ∧ rhs≠lhs.map (mapRow f) ∧
      Raw.case (P₆++lateRows++[tag])=.M ∧
      Raw.case (insertedMiddle++lateRows.map (mapRow f)++[mapRow f tag])=.M := by
  intro f lhs rhs
  have v : Valid (P₆++lateRows++[tag]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (insertedMiddle++lateRows.map (mapRow f)++[mapRow f tag]) :=
    valid_iff_syntax.mpr (by decide)
  have grows := straddling_inserted_span_length (H:=P₆) (K:=insertedMiddle)
    (List.prefix_append ..) (by decide) v w (by decide) (by decide) (by decide)
  change rhs.length=lhs.length+1 at grows
  refine ⟨grows,?_,by decide,by decide⟩
  intro no
  have l := congrArg List.length no
  rw [List.length_map] at l
  omega

#print axioms inserted_old_open_packet
#print axioms actual_straddle_strictly_longer
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
