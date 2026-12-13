import LogicUnity.Lanes.AstraA8.HistoryPacketSourceGuard
import LogicUnity.Lanes.AstraA8.HistoryInternalClearExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketSourceGuardExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open InternalClearExample (H₅)

theorem exact_receipt_in_high_packet :
    ∃ r∈InternalClearExample.ordinary, suitable r.1=true ∧ 3≤hd r ∧
      5∈names (H₅++InternalClearExample.ordinary) r := by
  let O := H₅++InternalClearExample.V++[InternalClearExample.caller]
  have v : Valid O := InternalClearExample.literal_internal_packet_promotes_source.1
  have stab : Stable H₅ := RawStableFrontier.stable_prefix v
    InternalClearExample.literal_internal_packet_promotes_source.2.1
    ((List.prefix_append ..).trans (List.prefix_append ..))
  apply exact_promoted_source_receipt (O:=O) (Z:=InternalClearExample.complete) v stab
    (by decide) (by decide) (by decide) (by decide)
  · unfold HasSource
    decide
  exact ⟨([3,4,5,8,9,10,11],3),by decide,by decide⟩

def H₆ : Pat := H₅++[nodeRow 0 6]
def lowerDonor : R := ([0,4,5,7,8],2)
def newRoot : R := ([3,4,6,9,10],2)
def lowerV : Pat := [lowerDonor,nodeRow 0 8,newRoot]
def lowerCaller : R := ([5,7,8,9,10,11],3)
def ordinaryRow : R := ([0,4,9,10,11],2)
def lowerOrdinary : Pat := lowerV++[ordinaryRow]
def lowerComplete : Pat := lowerV++[([0,4,6,9,10,11],3),([0,4,6,9,10,11,12],3)]

/-- A lower-headed packet really inserts old name 6, but it
isn't a new source and doesn't need to be paid above 5,4,3. -/
theorem low_head_does_not_require_all_old_names_saved :
    Valid (H₆++lowerV++[lowerCaller]) ∧ Stable (H₆++lowerV++[lowerCaller]) ∧
    Raw.case (H₆++lowerV++[lowerCaller])=.M ∧ H₆.length<cutLo lowerCaller ∧
    Clear [5,4,3] 7 (lowerV++[lowerCaller]) ∧
    M (H₆++lowerV++[lowerCaller])=some (H₆++lowerComplete) ∧
    names (H₆++lowerOrdinary) ordinaryRow=[6] ∧
    PacketNameSafe [5,4,3] 7 ordinaryRow [6] ∧
    6∉([5,4,3]:List ℕ) ∧ Clear [5,4,3] 7 lowerComplete := by
  have v : Valid (H₆++lowerV++[lowerCaller]) := valid_iff_syntax.mpr (by decide)
  have s : Stable (H₆++lowerV++[lowerCaller]) := by
    apply RawStableSweep.to_stable v
    intro j _ h
    change j<10 at h
    unfold RawCompletionNormal.ReadyAt Triv
    interval_cases j <;> decide
  exact ⟨v,s,by decide,by decide,by unfold Clear;decide,by decide,by decide,
    by unfold PacketNameSafe;decide,by decide,by unfold Clear;decide⟩

#print axioms exact_receipt_in_high_packet
#print axioms low_head_does_not_require_all_old_names_saved
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketSourceGuardExample
