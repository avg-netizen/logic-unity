import LogicUnity.Lanes.AstraA8.HistoryQuietSixDebt
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃ P₄)

def dormantSixW : Pat := P₄++[nodeRow 4 5,nodeRow 5 6,nodeRow 5 7]
def dormantSixCall : R := ([4,5,6,7,8,9],3)

local macro "six_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩)

local macro "six_save" u:term : tactic =>
  `(tactic| exact Real.cons $u (by decide)
    (simple_row (by decide) (by unfold Clear;decide)) (by decide) (by six_tape))

/-- The old ledger really contains 3 below head 4,
but the actual donor read does not use it. Thus
minimum head is not required, and saving 7 singly
leaves the irrelevant caller slot 6 unsaved. -/
theorem dormant_lower_receipt_still_allows_single_save_rank :
    3∈([5,4,3] : List ℕ) ∧ 3<hd dormantSixCall ∧
    Unbounded.liveLowerReceipts [5,4,3] dormantSixW dormantSixCall=∅ ∧
    ¬Horizon [7,5,4,3] dormantSixCall ∧ Ranked (dormantSixW++[dormantSixCall]) := by
  have u₀ : Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₁ : Real [3] P₃ := by six_save u₀
  have u₂ : Real [4,3] P₄ := by six_save u₁
  let V := P₄++[nodeRow 4 5]
  have v : Real [5,4,3] V := by six_save u₂
  have us : Real [5,4,3] (V++[nodeRow 5 6]) :=
    v.extend (simple_row (by decide) (by unfold Clear;decide)) (by six_tape)
  have uv : Real [5,4,3] ((V++[nodeRow 5 6])++[nodeRow 5 7]) :=
    us.extend (simple_row (by decide) (by unfold Clear;decide)) (by six_tape)
  have eq : ((V++[nodeRow 5 6])++[nodeRow 5 7])=dormantSixW := by decide
  rw [eq] at uv
  have tape : Six dormantSixW := by six_tape
  have call : Six (dormantSixW++[dormantSixCall]) := by six_tape
  have fit := History.copyFits call (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,by unfold Horizon;decide,
    one_input_fresh_rank_of_simple_external_receiver uv tape call (by decide) (by decide) fit
      (by unfold Saved;decide) (by decide) (by unfold History.needsTarget;decide) (by decide) (by decide)
      (by unfold Clear;decide) (by decide)⟩

#print axioms dormant_lower_receipt_still_allows_single_save_rank
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
