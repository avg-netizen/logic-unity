import LogicUnity.Lanes.AstraA8.HistoryOneLowerExactDebtRelay
import LogicUnity.Lanes.AstraA8.HistoryOneLowerFreshRelayExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

def upperPaidTwoRole : R := ([3,13,14,16,17,18],2)
def stageReceipts : List ℕ := [14,13,12,10,8,5,3]
def stageControl := oneLowerTile++[upperPaidTwoRole]

/-- The upper-paid case really admits a six-wide
two-input row with the new source 14. This checks
sharpness of the syntactic eligibility result, not
existence of a semantic rank failure. -/
theorem actual_upper_paid_two_role_control :
    Unbounded.Tape stageControl ∧
    Clear stageReceipts 16 (stageControl.drop 15) ∧
    Worlds.ExactUpperRelay 3 13 14 upperPaidTwoRole ∧
    ¬Clear stageReceipts.tail 16 (stageControl.drop 15) := by
  refine ⟨⟨valid_iff_syntax.mpr (by decide),by decide⟩,?_⟩
  exact ⟨by unfold Clear;decide,⟨by decide,by decide,.inl ⟨by decide,by decide⟩⟩,
    by unfold Clear;decide⟩

#print axioms actual_upper_paid_two_role_control
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
