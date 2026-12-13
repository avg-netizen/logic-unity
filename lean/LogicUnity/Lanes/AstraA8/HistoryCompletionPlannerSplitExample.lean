import LogicUnity.Lanes.AstraA8.HistoryCompletionPlannerSplit
import LogicUnity.Lanes.AstraA8.HistoryCompletionReceiptLedgerExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide Worlds

def completedLedgerTape : Pat := completionArchive++built

def lowGeneratedSeeds : Finset ℕ := {12}
def highGeneratedSeeds : Finset ℕ := {13,14}

theorem actual_split_completion_plans :
    let A := Unbounded.clearAugment completedLedgerTape completionOldReceipts ({7,8}∪lowGeneratedSeeds)
    let B := Unbounded.clearAugment completedLedgerTape completionOldReceipts ({7,8}∪highGeneratedSeeds)
    A≠B ∧ A.filter (·<12)=B.filter (·<12) ∧
      A.filter (·<12)=Unbounded.clearAugment completedLedgerTape completionOldReceipts {7,8} := by
  intro A B
  have valid : Valid (completionArchive++[firstOrdinary]) := valid_iff_syntax.mpr (by decide)
  have initial : Worlds.TileOlderPaid completionOldReceipts
      (completionArchive++[firstOrdinary]) (completionArchive.length+1) :=
    literal_completion_reopens_old_support.2.2.2.1
  have stable : Stable completionArchive := (actual_packet_seam false).2.1
  have e : finish (completionArchive++[firstOrdinary])=completedLedgerTape := by decide
  have d : Worlds.completionOldDebt completionOldReceipts completionArchive [firstOrdinary]={7,8} :=
    completion_reindexed_debt.1
  have n : completionArchive.length+1=12 := by decide
  have left := Worlds.completion_generated_seeds_old_projection (S:=lowGeneratedSeeds)
    valid stable initial (by decide)
  have right := Worlds.completion_generated_seeds_old_projection (S:=highGeneratedSeeds)
    valid stable initial (by decide)
  dsimp only at left right
  rw [e,d,n] at left right
  exact ⟨by decide,left.trans right.symm,left⟩

#print axioms actual_split_completion_plans
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
