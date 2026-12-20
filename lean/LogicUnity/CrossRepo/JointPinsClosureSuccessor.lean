import LogicUnity.CrossRepo.JointPinsClosureInfinite
import LogicUnity.CrossRepo.JointPinsFiniteGapRigidity

/-!
# A successor of a moved point is closed

Given a proper moved input, restrict the movement with its two
immediate successors as roofs. The resulting adjacent pair pins
the successor over the preceding parameters. An output works as
well if there is a later proper pin or if the roof is above the
first least top over that output.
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
variable {i : ℕ}

include hreg in
theorem successor_of_motion (w : q ⋖ p) (l : p < a) (H : FixedParam a q)
    (M : Motion d b t q) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,v⟩ := exists_covBy_of_noMaxOrder t
  have u : r ≤ q := le_of_not_gt (v.2 M.1)
  exact fixedParam_of_finiteGap_row (fun _ k => H.mono_left (w.le_of_lt k)) l
    (M.cover w v) (j:=1) (by decide) (u.trans_lt w.lt) w.lt rfl (iterSucc_one.mpr v)

include hreg in
theorem successor_input (w : q ⋖ p) (l : p < a) (H : FixedParam a q)
    (e : E n x y) (j : i < n) (v : x i < y i) (k : y i = q) : FixedParam a p := by
  subst q
  exact successor_of_motion hreg w l H (descend hreg e
    (JointPinsCoreHardWalls.reach_refl _) j (e.shape.right _ _ j le_rfl) v)

include hreg in
theorem successor_output (w : q ⋖ p) (l : p < a) (H : FixedParam a q)
    (e : E n x y) (j : i < s) (m : s < n) (v : x i < y i) (k : x i = q) :
    FixedParam a p := by
  subst q
  obtain ⟨_,_,V⟩ := proper_lower hreg e j m v
  exact successor_of_motion hreg w l H V

include hreg in
theorem successor_above (w : q ⋖ p) (l : p < a) (H : FixedParam a q)
    (e : E n x y) (j : i < n) (v : x i < y i) (k : x i = q)
    (U : EndAt q t) (g : t < y n) : FixedParam a p := by
  subst q
  have m := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) v
  cases m.long hreg U g 1 with
  | step V _ => exact successor_of_motion hreg w l H V

theorem predecessor_fixed (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (e : E n x y) (j : i < n) (k : y i = q) : x i = q := by
  refine Eq.trans ((e.shape.le _ j.le).eq_or_lt.resolve_right ?_) k
  exact fun v => leastFailParam_not_fixedParam hreg gap (successor_input hreg w
    (leastFailParam_lt_stageOne hreg gap) (fixedParam_of_lt_leastFailParam hreg gap w.lt)
    e j v k)

theorem predecessor_last (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (e : E n x y) (j : i < n) (k : x i = q) (v : x i < y i) (U : EndAt q t) :
    i+1 = n ∧ y n ≤ t := by
  have Z := leastFailParam_not_fixedParam hreg gap
  have l := leastFailParam_lt_stageOne hreg gap
  have H := fixedParam_of_lt_leastFailParam hreg gap w.lt
  refine ⟨le_antisymm j (le_of_not_gt ?_),le_of_not_gt ?_⟩
  · exact fun h => Z (successor_output hreg w l H e (Nat.lt_succ_self i) h v k)
  exact fun h => Z (successor_above hreg w l H e j v k U h)

theorem predecessor_high (gap : S < C) (w : q ⋖ leastFailParam hreg gap)
    (e : E n x y) (j : i < n) (g : S ≤ y n) : x i = q ↔ y i = q := by
  refine ⟨fun k => ?_,predecessor_fixed hreg gap w e j⟩
  obtain ⟨t,U⟩ := endpoint hreg (w.lt.trans (leastFailParam_lt_stageOne hreg gap))
  rcases (e.shape.le _ j.le).eq_or_lt with r|r
  · exact r.symm.trans k
  exact ((U.below hreg).not_ge (g.trans (predecessor_last hreg gap w e j k r U).2)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_input
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_output
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.predecessor_high
