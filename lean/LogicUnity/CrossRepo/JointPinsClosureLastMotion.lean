import LogicUnity.CrossRepo.JointPinsClosureSecondLiftable

/-!
# A residual obstruction has exactly one possible input and roof

At a least stuck limit the two-point separation argument and the
second-point substitution leave just a+2 as a possible later motion
input in the proper band. Its only possible roof is a+3.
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


open JointPinsClosureStuckLimit (QuietObstruction BelowStuckLimitDichotomy
  stuck_limit_band_motion_constraints stuck_limit_two_point_separation)
variable {r u' δ : Ω} {i : ℕ}

theorem ProperBand.last_motion (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : BelowStuckLimitDichotomy hreg q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) u' d r) (g : a < r) (k : r ≤ c) :
    p ⋖ r ∧ r ⋖ u' := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have h := (stuck_limit_band_motion_constraints hreg U K B M N g k).1
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder p
  have v := le_of_not_gt (w.2 h)
  have A := (Reach.lower B.top.1 g.le k).param B.first.lt
  have Y : b = r := v.eq_or_lt.resolve_right (by
    intro l
    have G := B.step.lt.trans w.lt
    have J := (B.second_terminal hreg U M w v k).pull_motion hreg v N (B.first.lt.trans G)
    have V := JointPinsLaneThresholds.E1_of_reach B.first.lt G.le v
      (Reach.lower B.top.1 g.le k)
    exact stuck_limit_two_point_separation hreg U K N (k.trans B.high) ⟨_,M⟩ J G l A V)
  exact ⟨Y ▸ w,U.immediate hreg N⟩

theorem ProperBand.late_mark (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : BelowStuckLimitDichotomy hreg q d t δ)
    (M : Motion (o) p d a) (w : p ⋖ b) (s' : b ⋖ r)
    (e : E n x y) (h : r < y n) (v : y n < δ)
    (j : i < n) (g : d ≤ y i) (l : y i ≤ c) :
    Marked (Response n x y E E) (y n) d d := by
  have X := U.limit.floor e v j g (l.trans B.high)
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j.le).trans (l.trans B.high)))
  refine (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right ?_
  rintro ⟨z,N⟩
  have T := s'.lt.trans_le (z.le_of_lt h)
  have A := B.step.lt.trans (w.lt.trans T)
  exact (B.last_motion hreg U K M N A l).1.2 w.lt T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.last_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.late_mark
