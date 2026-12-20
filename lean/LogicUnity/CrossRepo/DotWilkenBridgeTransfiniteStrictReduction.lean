import LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictReduction
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenBridgeNativeSecondTower (G)
open DotWilkenBridgeTransfiniteStrictArithmetic DotWilkenBridgeTransfiniteStrictWall
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomOvershootArithmetic
open RnKappaRecursion
open Wilken2021W82CountableBlockKappaDepth Wilken2021W98RecursiveEmptyScopeKappa Wilken2021W177CriticalKappaEvaluation
noncomputable section

theorem logend_of_power (r : O) : logend ((ω:O)^r)=r := by
  rw [logend,if_neg (opow_ne_zero _ omega0_pos.ne')]
  change log ω (tEnd ((ω:O)^r))=r
  rw [tEnd_of_principal (isPrincipal_add_omega0_opow r) (opow_ne_zero _ omega0_pos.ne'),
    log_opow one_lt_omega0]

theorem every_smaller_wall_is_probed_by_a_strict_carrier {R : Rows}
    (hR : presents (·≤2) false R) {r : O} (B : r < secondCoefficientPoint) :
    let a := strictBranch ((ω:O)^r)
    a < secondCoefficientPoint ∧
      (lhVal a=(trackingPair [] a).total ↔ lhVal r=(trackingPair [] r).total) := by
  have T : (ω:O)^r < secondCoefficientPoint :=
    ((isNormal_opow one_lt_omega0).strictMono B).trans_eq second_coefficient_eps
  have A := ((isNormal_deriv G).strictMono T).trans_eq strict_branch_fixed_at_end
  exact ⟨A,by simpa only [logend_of_power] using transfinite_strict_wall_iff_smaller_residual hR A⟩

theorem entire_strict_band_wall_agreement_iff_full_lower_wall_agreement {R : Rows}
    (hR : presents (·≤2) false R) :
    (∀ i : O,strictBranch i < secondCoefficientPoint →
      lhVal (strictBranch i)=(trackingPair [] (strictBranch i)).total) ↔
      ∀ r < secondCoefficientPoint, lhVal r=(trackingPair [] r).total := by
  constructor
  · intro S r R
    obtain ⟨I,F⟩ := every_smaller_wall_is_probed_by_a_strict_carrier hR R
    exact F.1 (S _ I)
  · intro S i I
    exact (transfinite_strict_wall_iff_smaller_residual hR I).2
      (S _ ((logend_le_self i).trans_lt ((index_lt_strict_branch_below_end I).trans I)))

theorem strict_carrier_cannot_be_first_wall_mismatch {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (C : strictBranch i < secondCoefficientPoint)
    (H : ∀ j < strictBranch i,lhVal j=(trackingPair [] j).total) :
    lhVal (strictBranch i)=(trackingPair [] (strictBranch i)).total :=
  (transfinite_strict_wall_iff_smaller_residual hR C).2
    (H _ ((logend_le_self i).trans_lt (index_lt_strict_branch_below_end C)))

#print axioms every_smaller_wall_is_probed_by_a_strict_carrier
#print axioms entire_strict_band_wall_agreement_iff_full_lower_wall_agreement
#print axioms strict_carrier_cannot_be_first_wall_mismatch
end
end LogicUnity.CrossRepo.DotWilkenBridgeTransfiniteStrictReduction
