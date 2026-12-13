import LogicUnity.Lanes.AstraA8.HistoryWideReceiptQuota
import LogicUnity.Lanes.AstraA8.HistoryUnboundedRelayArityExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

def quotaLabels : List ℕ := [17,13,10,6,5,4,3]

/-- On two literal forward relays the lower receipt
count grows by exactly the old arity, 0→3→5, while
arity falls 3→2→1. These are controls for the charge,
not alleged semantic failures. -/
theorem literal_receipt_quota_is_sharp :
    rawStep (arityArchive++[arityCaller₃]) 0=some (arityP₂++[arityCaller₂]) ∧
    rawStep (arityP₂++[arityCaller₂]) 0=some (arityP₁++[arityCaller₁]) ∧
    (Unbounded.lowerReceipts quotaLabels (hd arityCaller₃)).card=0 ∧
    (Unbounded.lowerReceipts quotaLabels (hd arityCaller₂)).card=3 ∧
    (Unbounded.lowerReceipts quotaLabels (hd arityCaller₁)).card=5 ∧
    (Unbounded.lowerReceipts quotaLabels (hd arityCaller₃)).card+arity arityCaller₃=
      (Unbounded.lowerReceipts quotaLabels (hd arityCaller₂)).card ∧
    (Unbounded.lowerReceipts quotaLabels (hd arityCaller₂)).card+arity arityCaller₂=
      (Unbounded.lowerReceipts quotaLabels (hd arityCaller₁)).card ∧
    Unbounded.ReceiptQuota quotaLabels quotaLabels arityCaller₃ arityCaller₂ ∧
    Unbounded.ReceiptQuota quotaLabels quotaLabels arityCaller₂ arityCaller₁ := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    .inr ⟨by decide,by decide⟩,.inr ⟨by decide,by decide⟩⟩

#print axioms literal_receipt_quota_is_sharp
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
