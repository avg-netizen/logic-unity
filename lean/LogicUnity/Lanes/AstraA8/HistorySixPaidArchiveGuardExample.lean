import LogicUnity.Lanes.AstraA8.HistorySixPaidArchiveGuard
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃)

def sixStageW : Pat := P₃++[nodeRow 3 4,nodeRow 4 5,nodeRow 5 6]
def sixStageCall : R := ([3,4,5,6,7,8],3)

local macro "six_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩)

local macro "six_save" u:term : tactic =>
  `(tactic| exact Real.cons $u (by decide)
    (simple_row (by decide) (by unfold Clear;decide)) (by decide) (by six_tape))

/-- The plan has two genuine saved stages in the
original width-six class. The late donor image is
6; the intermediate caller name 5 must be paid
first to preserve the horizon. -/
theorem actual_clean_six_two_stage_payment :
    History.needsTarget [4,3] sixStageW sixStageCall ∧
    Unbounded.Due [4,3] sixStageCall sixStageW.length=[5,6] ∧
    Worlds.Plan Six sixStageW [4,3] [5,6] := by
  have u₀ : Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₁ : Real [3] P₃ := by six_save u₀
  have u₂ : Real [4,3] (P₃++[nodeRow 3 4]) := by six_save u₁
  have u₃ : Real [5,4,3] ((P₃++[nodeRow 3 4])++[nodeRow 4 5]) := by six_save u₂
  have us : Real [6,5,4,3] (((P₃++[nodeRow 3 4])++[nodeRow 4 5])++[nodeRow 5 6]) := by six_save u₃
  have eq : (((P₃++[nodeRow 3 4])++[nodeRow 4 5])++[nodeRow 5 6])=sixStageW := by decide
  rw [eq] at us
  have t : Six sixStageW := by six_tape
  have qt : Six (sixStageW++[sixStageCall]) := by six_tape
  have world : Worlds.Real Six [4,3] sixStageW := sparse_six_real_eq.mp us.tail.tail
  have due : Unbounded.Due [4,3] sixStageCall sixStageW.length=[5,6] := by decide
  have real : Worlds.Real Six (Unbounded.Paid [4,3] sixStageCall sixStageW.length) sixStageW := by
    change Worlds.Real Six [6,5,4,3] sixStageW
    exact sparse_six_real_eq.mp us
  have pay := (six_plan_iff_paid world t (rowAt_last qt.1) (by unfold Horizon;decide) le_rfl).mpr real
  rw [due] at pay
  exact ⟨by unfold History.needsTarget;decide,due,pay⟩

#print axioms actual_clean_six_two_stage_payment
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
