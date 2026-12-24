import LogicUnity.CrossRepo.DotEClosureOriginBounds
import LogicUnity.CrossRepo.ClosureEStraddle
import LogicUnity.CrossRepo.JointPinsAllRoofThreshAndWidthOne
import LogicUnity.CrossRepo.ImageCoreCrossingCore
import LogicUnity.CrossRepo.JointPinsLowerCutAlgebra
/-! closure-e-transfer: the steps of A-R2312, read for E. Combines known theorems. -/
namespace LogicUnity.CrossRepo.ClosureETransfer
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsOpusRestart
open JointPinsStageOneParamThreshold JointPinsAllRoofThreshAndWidthOne RoadELeast ClosureEStraddle
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Step 3 in its literal form is false for E: at every point above the least one and at most C
there is a row with a low entry and a high entry besides the roof. -/
theorem cut_fails (hreg : OmegaRegular Ω) {D : Ω} (l : botElem hreg < D) (h : D ≤ coreLimit hreg) :
    ∃ x y : ℕ → Ω, E 1 x y ∧ x 0 = y 0 ∧ x 0 < D ∧ D ≤ x 1 ∧ x 1 < y 1 := by
  haveI := hreg.noMaxOrder
  obtain ⟨b, cb⟩ := exists_gt (coreLimit hreg)
  exact ⟨_, _, E1_of_reach_lt (l.trans_le h) (coreLimit_isCore hreg b cb), rfl, l, h, cb⟩

/-- What does hold at S: no coordinate crosses. So a mixed row splits into a low and a high block. -/
theorem mixed_split (hreg : OmegaRegular Ω) {n : ℕ} {x y : ℕ → Ω} (e : E n x y)
    (roof : (iterCore hreg 1).1 ≤ y n) :
    (iterCore hreg 1).1 ≤ x n ∧ ∀ i ≤ n, (x i < (iterCore hreg 1).1 ↔ y i < (iterCore hreg 1).1) := by
  have nc := noCross_stageOne hreg
  exact ⟨not_lt.mp fun l => (nc n x y e n le_rfl l).not_ge roof,
    fun i hi => ⟨nc n x y e i hi, (e.shape.le i hi).trans_lt⟩⟩

/-- Steps 1, 2 and 4 carry over: a copy below S with the upper part above the lower part. -/
theorem free_part (hreg : OmegaRegular Ω) (F : Finset Ω) :
    ∃ f, PosMap F f ∧ (∀ p ∈ F, f p < (iterCore hreg 1).1) ∧
      ∀ p ∈ F, p < (iterCore hreg 1).1 → ∀ q ∈ F, (iterCore hreg 1).1 ≤ q → p < f q := by
  classical
  rcases (F.filter (· < (iterCore hreg 1).1)).eq_empty_or_nonempty with e | ne
  · obtain ⟨f, P, B⟩ := DotEClosureOriginBounds.positive_copy_stageOne hreg F
    exact ⟨f, P, B, fun p hp l => by
      have : p ∈ F.filter (· < (iterCore hreg 1).1) := Finset.mem_filter.mpr ⟨hp, l⟩
      rw [e] at this; exact absurd this (Finset.notMem_empty _)⟩
  have al := (Finset.mem_filter.mp ((F.filter (· < (iterCore hreg 1).1)).max'_mem ne)).2
  obtain ⟨t, w, ⟨k, Dt, ht⟩, at', tw, ws⟩ := limitOfTops_stageOne hreg _ al
  obtain ⟨V, tV, pinV⟩ := pin_of_pinnedBelow (pinnedBelow_of_leastTop ht)
  obtain ⟨f, P, B⟩ := DotEClosureOriginBounds.positive_copy_stageOne hreg (F ∪ V)
  refine ⟨f, P.sub Finset.subset_union_left, fun p hp => B p (Finset.mem_union_left _ hp), ?_⟩
  intro p hp l q hq sq
  have pt : p ≤ t := ((F.filter _).le_max' p (Finset.mem_filter.mpr ⟨hp, l⟩)).trans at'
  exact (pt.trans (pinV f (P.sub Finset.subset_union_right))).trans_lt
    (P.mono t (Finset.mem_union_right _ tV) q (Finset.mem_union_left _ hq)
      ((tw.trans ws).trans_le sq))

/-- Step 5 for one fixed low pin which the copy does not lower. -/
theorem one_pin {F : Finset Ω} {f : Ω → Ω} (P : PosMap F f) {e s b : Ω} (eF : e ∈ F) (sF : s ∈ F)
    (bF : b ∈ F) (r : E 1 (cons e (fun _ => s)) (cons e (fun _ => b))) (up : e ≤ f e) :
    E 1 (cons e (fun _ => f s)) (cons e (fun _ => f b)) := by
  refine E_lower_param (p := f e) up ?_
  refine (P.keep 1 _ _ r ?_).congr ?_ ?_
  · intro i hi; rcases i with _ | i
    exacts [⟨eF, eF⟩, ⟨sF, bF⟩]
  · intro i hi; rcases i with _ | i <;> rfl
  · intro i hi; rcases i with _ | i <;> rfl

#print axioms cut_fails
#print axioms mixed_split
#print axioms free_part
#print axioms one_pin
#print axioms stageOne_eq_coreLimit_iff_straddle
#print axioms stageOne_eq_coreLimit_of_relCut
#print axioms JointPinsLowerCutAlgebra.lowerCut_eps0_mul_omega_add_three_mul_omega
#print axioms ImageCoreCofinalLift.positive_stage_eq_core
end LogicUnity.CrossRepo.ClosureETransfer
