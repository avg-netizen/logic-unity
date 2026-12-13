import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedger
import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptOriginsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

def receiptShift (x : ℕ) : ℕ := if x≤2 then x else x+1

def reindexedCompletionArchive : Pat :=
  base++[nodeRow 0 3]++(completionArchive.drop 2).map (mapRow receiptShift)

private theorem receiptRen : Ren completionArchive.length reindexedCompletionArchive.length
    (fun _=>True) receiptShift := by
  have len : reindexedCompletionArchive.length=completionArchive.length+1 := by decide
  refine ⟨by decide,by decide,fun _ _=>trivial,fun x h=>by simp [receiptShift,h],
    fun _ _=>trivial,?_,?_⟩
  · intro x hx
    have l : 2≤completionArchive.length := by decide
    simp only [receiptShift,if_neg (by omega : ¬x≤2),len]
    omega
  · intro x y _ _ h
    unfold receiptShift
    split <;> split <;> omega

/-- Both the exact list of new old obligations and the
minimal augmentation move across a genuine root pad. -/
theorem completion_reindexed_debt :
    completionOldDebt completionOldReceipts completionArchive [firstOrdinary]={7,8} ∧
    completionOldDebt (completionOldReceipts.map receiptShift) reindexedCompletionArchive
      ([firstOrdinary].map (mapRow receiptShift))={8,9} := by
  have matchOld : OldCompletionRoutes completionArchive reindexedCompletionArchive
      [firstOrdinary] receiptShift := by
    unfold OldCompletionRoutes
    decide
  have e := completionOldDebt_map (Γ:=completionOldReceipts) receiptRen (fun _ _=>trivial) (fun _ _ _ _ _ _=>trivial) matchOld
  have n : completionOldDebt completionOldReceipts completionArchive [firstOrdinary]={7,8} := by decide
  exact ⟨n,e.trans (by rw [n]; decide)⟩

def frozenPrefix : Pat := completionArchive.take 8

def shorterAppend : Pat := [nodeRow 8 9,nodeRow 8 10,nodeRow 0 11,firstOrdinary]
def longerAppend : Pat := [nodeRow 8 9,nodeRow 9 10,nodeRow 0 11,firstOrdinary]

/-- Different actual route lengths and different
finished lengths, but the exact same old deficit:
the extra insertion is born inside the tile. -/
theorem same_debt_different_generated_faces :
    Valid (frozenPrefix++shorterAppend) ∧ Valid (frozenPrefix++longerAppend) ∧
    names (frozenPrefix++shorterAppend) firstOrdinary=[7,8] ∧
    names (frozenPrefix++longerAppend) firstOrdinary=[7,8,9] ∧
    completionOldDebt [4,3] frozenPrefix shorterAppend={7,8} ∧
    completionOldDebt [4,3] frozenPrefix longerAppend={7,8} ∧
    (finish (frozenPrefix++shorterAppend)).length <
      (finish (frozenPrefix++longerAppend)).length := by
  exact ⟨valid_iff_syntax.mpr (by decide),valid_iff_syntax.mpr (by decide),
    by decide,by decide,by decide,by decide,by decide⟩

#print axioms completion_reindexed_debt
#print axioms same_debt_different_generated_faces
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
