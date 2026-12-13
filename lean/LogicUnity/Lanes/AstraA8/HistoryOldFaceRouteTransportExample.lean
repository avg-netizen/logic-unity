import LogicUnity.Lanes.AstraA8.HistoryOldFaceRouteTransport
import LogicUnity.Lanes.AstraA8.HistorySharedPacketFacesExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

/-- Two actual completion packets have different
physical lengths. A face at local index 1 in the
short packet and local index 3 in the long packet
agree on every field ≤8. The generated tail has
an additional 9, so their full rows do not agree. -/
theorem unequal_faces_same_old_depth :
    (∀ x≤8, x∈(shortChainOut.getD 12 ([],0)).1 ↔
      x∈(longChainOut.getD 14 ([],0)).1) ∧
    9∉(shortChainOut.getD 12 ([],0)).1 ∧
    9∈(longChainOut.getD 14 ([],0)).1 := by
  have rr : RowAt 12 firstOrdinary := rowAt_last (valid_iff_syntax.mpr (by decide) :
    Valid (control false++[firstOrdinary]))
  have F : Ren 8 8 (fun _=>True) id :=
    ⟨by decide,le_rfl,by simp,fun _ _=>rfl,by simp,by simp,fun _ _ lt=>lt⟩
  have a : shortChainOut.getD 12 ([],0)=(compBlock firstOrdinary 12 [7,8]).getD 1 ([],0) := by decide
  have b : longChainOut.getD 14 ([],0)=(compBlock (mapRow id firstOrdinary) 12 [7,8,9]).getD 3 ([],0) := by decide
  refine ⟨?_,by decide,by decide⟩
  intro x old
  rw [a,b]
  exact (old_field_at_matched_face F rr (by simpa [mapRow] using rr)
    (by decide) (by decide) (by decide) old trivial
    (by decide) (by decide) (by simp) (by simp) (by decide) (by decide) (by decide)).symm

#print axioms unequal_faces_same_old_depth
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
