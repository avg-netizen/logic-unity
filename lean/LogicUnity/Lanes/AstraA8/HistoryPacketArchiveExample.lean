import LogicUnity.Lanes.AstraA8.HistoryPacketArchive
import LogicUnity.Lanes.AstraA8.HistorySparseSeamExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide

def control (seam : Bool) : Pat :=
  base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,([3,4,5,6,7],2),
    nodeRow (if seam then 4 else 3) 7,nodeRow 7 8,nodeRow 0 9,nodeRow 8 10,nodeRow 0 11]

def caller : R := ([5,6,7,10,12,13],3)
def built : Pat := [([3,4,7,10,12,13],3),([3,4,7,8,10,12,13,14],4),
  ([3,4,7,8,10,12,13,14,15],4)]
def returning : R := ([3,4,7,8,10,12,13,14,15],4)

private theorem stable_control (b : Bool) : Stable (control b) := by
  have v : Valid (control b) := by cases b <;> exact valid_iff_syntax.mpr (by decide)
  apply RawStableSweep.to_stable v
  intro j _ h
  unfold RawCompletionNormal.ReadyAt
  rw [List.getD_eq_getElem _ _ h]
  change suitable (control b)[j].1=true → Triv (control b) (control b)[j]
  intro awake
  have bounds := gap_bounds (v.rows j h) awake
  apply (RawStableCopy.triv_iff_predecessor v bounds.1 (by omega)).mpr
  have fv : ∀ r∈control b, suitable r.1=true → predecessor (control b) (gapHi r)≤gapLo r := by
    cases b <;> unfold control <;> decide
  exact fv _ (List.getElem_mem _) awake

/-- The bottom-edge obligation can really fail for a used input
of a generated M face. Both parent and face are literal successful
M clauses. Only the old predecessor of the used input is changed. -/
theorem actual_packet_seam (b : Bool) :
    Valid (control b++[caller]) ∧ Stable (control b) ∧
    Raw.case (control b++[caller])=.M ∧ M (control b++[caller])=some (control b++built) ∧
    Raw.case (control b++built)=.M ∧
    cutLo returning=8 ∧ cutHi returning=10 ∧
    (∃ row∈spanRows (control b) returning,7∈row.1) ∧
    act returning 7=13 ∧ predecessor (control b++built) 13=12 ∧
    (act returning (predecessor (control b) 7)=12 ↔ b=true) := by
  refine ⟨?_,stable_control b,?_,?_,?_,by decide,by decide,?_,by decide,?_,?_⟩
  · cases b <;> exact valid_iff_syntax.mpr (by decide)
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · exact ⟨nodeRow 7 8,by cases b <;> decide,by decide⟩
  · cases b <;> decide
  · cases b <;> decide

#print axioms actual_packet_seam
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
