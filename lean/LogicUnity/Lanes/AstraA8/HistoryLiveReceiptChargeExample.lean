import LogicUnity.Lanes.AstraA8.HistoryLiveReceiptCharge
import LogicUnity.Lanes.AstraA8.HistoryLiveLowerSaveExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)

def swapPrefix : Pat := P₅++Worlds.rootBuffer 5 2
def swapArchive (n : ℕ) : Pat := swapPrefix++[nodeRow n 8]++Worlds.rootBuffer 8 2
def swapSaved : List ℕ := [10,9,8,7,6,5,4,3]
def swapCall : R := ([5,8,9,10,11,12],3)

private theorem swap_worlds : Unbounded.Real swapSaved (swapArchive 3) ∧
    Unbounded.Real swapSaved (swapArchive 4) := by
  have s : Unbounded.Real [7,6,5,4,3] swapPrefix :=
    (Worlds.append_rootSlots (W:=P₅) ⟨valid_iff_syntax.mpr (by decide),by decide⟩
      Unbounded.PaymentExample.dense_middle 2).2
  have left : Unbounded.Real [8,7,6,5,4,3] (swapPrefix++[nodeRow 3 8]) :=
    Worlds.Real.cons Unbounded.policy s (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide))
      (by decide) ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have right : Unbounded.Real [8,7,6,5,4,3] (swapPrefix++[nodeRow 4 8]) :=
    Worlds.Real.cons Unbounded.policy s (by decide)
      (Unbounded.simple_row (.inl (by decide)) (by unfold Clear;decide))
      (by decide) ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  exact ⟨(Worlds.append_rootSlots ⟨valid_iff_syntax.mpr (by decide),by decide⟩ left 2).2,(Worlds.append_rootSlots ⟨valid_iff_syntax.mpr (by decide),by decide⟩ right 2).2⟩

/-- With every receipt retained, substituting an
unrelated archive can change the actual live role.
No receipt was added, neither caller changed, and
the two successful literal M writes differ exactly
in the older source that is copied. -/
theorem identical_receipts_do_not_pin_live_role :
    Unbounded.Real swapSaved (swapArchive 3) ∧ Unbounded.Real swapSaved (swapArchive 4) ∧
    M (swapArchive 3++[swapCall])=some (swapArchive 3++[nodeRow 3 11]) ∧
    M (swapArchive 4++[swapCall])=some (swapArchive 4++[nodeRow 4 11]) ∧
    Unbounded.liveLowerReceipts swapSaved (swapArchive 3) swapCall={3} ∧
    Unbounded.liveLowerReceipts swapSaved (swapArchive 4) swapCall={4} := by
  exact ⟨swap_worlds.1,swap_worlds.2,by decide,by decide,by decide,by decide⟩

theorem genuinely_paid_but_not_live :
    (Unbounded.lowerReceipts dormantLowerReceiptList (hd oneLowerOuter)).card=2 ∧
    Unbounded.liveLowerReceipts dormantLowerReceiptList oneLowerArchive oneLowerOuter={3} :=
  ⟨by decide,by decide⟩

#print axioms identical_receipts_do_not_pin_live_role
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
