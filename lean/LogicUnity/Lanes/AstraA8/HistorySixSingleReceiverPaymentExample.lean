import LogicUnity.Lanes.AstraA8.HistorySixSingleReceiverPayment
import LogicUnity.Lanes.AstraA8.HistorySixPaidArchiveGuardExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₃)

def skipMiddleW : Pat := P₃++[nodeRow 3 4,nodeRow 4 5,nodeRow 4 6]

local macro "six_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩)

local macro "six_save" u:term : tactic =>
  `(tactic| exact Real.cons $u (by decide)
    (simple_row (by decide) (by unfold Clear;decide)) (by decide) (by six_tape))

/-- Only the last receiving row changes from the
two-stage control. It spends saved 4, not the
intermediate slot 5. The actual read can rank
after paying 6 alone even though the enlarged
list does not satisfy the whole-caller Horizon. -/
theorem literal_skip_unused_middle_receipt :
    Unbounded.Due [4,3] sixStageCall skipMiddleW.length=[5,6] ∧
    Real [6,4,3] skipMiddleW ∧ ¬Horizon [6,4,3] sixStageCall ∧
    Ranked (skipMiddleW++[sixStageCall]) := by
  have u₀ : Real [] base :=
    ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp ⟨_,.zero (by decide)⟩⟩
  have u₁ : Real [3] P₃ := by six_save u₀
  have u₂ : Real [4,3] (P₃++[nodeRow 3 4]) := by six_save u₁
  let V := (P₃++[nodeRow 3 4])++[nodeRow 4 5]
  have v : Real [4,3] V := by
    exact u₂.extend (simple_row (by decide) (by unfold Clear;decide)) (by six_tape)
  have us : Real [6,4,3] (V++[nodeRow 4 6]) := by six_save v
  have same : V++[nodeRow 4 6]=skipMiddleW := by decide
  rw [same] at us
  have w : Six skipMiddleW := by six_tape
  have t : Six (skipMiddleW++[sixStageCall]) := by six_tape
  have row := rowAt_last t.1
  have pd : Block [4,3] 6 (skipMiddleW.drop (6-1)) := by
    change Block [4,3] 6 [nodeRow 4 6]
    exact simple_row (by decide) (by unfold Clear;decide)
  have big : 3≤hd sixStageCall := by decide
  have fit := History.copyFits t big (by decide)
  obtain ⟨_,yes⟩ := six_fresh_single_receiver_payment us.tail w t big (by decide) fit
    (by unfold Saved;decide) (by decide) (by unfold History.needsTarget;decide) pd
  refine ⟨by decide,us,by unfold Horizon;decide,yes.resolve_right ?_⟩
  rintro ⟨g,K,C,r,move,pin,_,⟨s,ms,_,sameHead,_⟩,_,bad,_⟩
  have ls : spanRows skipMiddleW sixStageCall=[nodeRow 3 4] := by decide
  rw [ls] at ms
  obtain rfl := List.mem_singleton.mp ms
  have hz : hd r=0 := sameHead.symm.trans (by decide)
  have out := (move.ren_comp pin (act_ren row big)).head r
  have hi := bad.moving.1
  rw [out,hz] at hi
  change 3≤g (act sixStageCall 0) at hi
  rw [(act_ren row big).fix _ (by decide)] at hi
  change 3≤g 0 at hi
  rw [move.fix _ (by decide)] at hi
  omega

#print axioms literal_skip_unused_middle_receipt
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
