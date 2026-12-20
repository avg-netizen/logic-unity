import LogicUnity.CrossRepo.JointPinsClosureRootReset

/-!
# Successor closure at every recurrent predecessor

If the successor were the first failing parameter, all lower
parameters would be fixed and the successor could slide upward.
Recurrence of the predecessor would then extend its reach past
every finite successor. The rooted reset contradicts the failure.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsFiniteGapRigidity
open JointPinsSuccInsertInduction (CanSlideUp leastTrap leastTrap_gt_and_limit
  reach_iff_at_leastTrap canSlideUp_of_lowerPin_and_not_fixedParam)

omit [WellFoundedLT Ω] in
theorem FiniteLayer.below (U : FiniteLayer q b) (k : q < a)
    (L : ∀ z < a, ∃ v, z < v ∧ v < a) : b < a := by
  obtain ⟨m,H⟩ := U
  induction m generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp H
    exact k
  | succ m ih =>
    obtain ⟨r,K,s⟩ := H
    obtain ⟨z,g,l⟩ := L _ (ih K)
    exact (le_of_not_gt (s.2 g)).trans_lt l

theorem long_of_slide (I : InputRigid (o) q) (A : CanSlideUp a p)
    (w : q ⋖ p) (l : p ≤ a) (R : Recurrent q) :
    LongRigid (o) q := by
  obtain ⟨h,_,L⟩ := leastTrap_gt_and_limit l A
  have V := (reach_iff_at_leastTrap l A w.lt).mp ((next_iff w).mpr R)
  exact ⟨I,fun _ v => V.lower v.le (v.below (w.lt.trans h) L).le⟩

include hreg in
theorem successor_recurrent (R : Recurrent q) (w : q ⋖ p)
    (l : p < a) (V : FixedParam a q) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (w.le_of_lt h)) l ⟨q,w.lt⟩ ((lowerPin_of_covBy w).below _) K
  have I : InputRigid (o) q :=
    fun _ _ M => K (successor_of_motion hreg w l V M)
  have D := long_of_slide hreg I A w l.le R
  have J := (root_reset hreg D A w a).based
  exact K (fun b u => J.age (V b u) (.inr ⟨1,iterSucc_one.mpr w⟩) l)

theorem predecessor_not_recurrent (gap : S < C) (w : q ⋖ leastFailParam hreg gap) :
    ¬ Recurrent q :=
  fun R => leastFailParam_not_fixedParam hreg gap
    (successor_recurrent hreg R w (leastFailParam_lt_stageOne hreg gap)
      (fixedParam_of_lt_leastFailParam hreg gap w.lt))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_recurrent
#print axioms LogicUnity.CrossRepo.JointPinsClosure.predecessor_not_recurrent
