import LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalSolved
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapComparison

namespace LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalConsequences
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeWeakDiagonalSolved
open DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeNativeSecondTower (G G_eps G_normal G_admits_limit)
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomCopy
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedCapComparison
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSuccZero_eq_V secOmegaSucc_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open AnswerCoreFirstChainThreshold
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 4200000

theorem veblen_landmark_below_first_diagonal {δ : O} (D : δ<secOmegaSuccZero) :
    veblenWith G δ 0<secOmegaSuccZero := by
  have N : IsNormal (fun α=>veblenWith G α 0) :=
    isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos
  have C := N.strictMono D
  have E : veblenWith G secOmegaSuccZero 0=secOmegaSuccZero := by
    rw [arithmetic_diagonal_eq_derivative_zero]
    exact deriv_fp N 0
  exact C.trans_eq E

theorem exact_mixed_host_sets_through_first_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {δ a : O} (D : δ<secOmegaSuccZero) (A : a≤secOmegaSuccZero) :
    MixedHost R δ a ↔ a∈Set.range (veblenWith G δ) :=
  weak_order_exact_suffices_for_all_mixed_coefficients hR arithmetic_diagonal_below_native_host.le
    (actual_weak_order_through_first_diagonal hR).2 arithmetic_before_diagonal_is_proper δ D a A

theorem exact_mixed_native_mu_wall_at_every_branch_position_before_diagonal
    {R : Rows} (hR : presents (·≤2) false R) {δ i : O}
    (W : ω≤δ) (D : δ<secOmegaSuccZero) (A : veblenWith G δ i≤secOmegaSuccZero)
    (I : i<veblenWith G δ i) :
    let a := veblenWith G δ i
    muVal R a=mixedIndex a δ ∧ lhVal a=mixedGrid R a δ+lhVal (logend δ+logend i) :=
  mixed_arithmetic_branch_native_mu_wall_of_weak_order hR arithmetic_diagonal_below_native_host.le
    (actual_weak_order_through_first_diagonal hR).2 arithmetic_before_diagonal_is_proper W D A I

theorem all_mixed_first_hosts_and_repaired_mu_before_first_diagonal
    {R : Rows} (hR : presents (·≤2) false R) {δ : O} (W : ω≤δ) (D : δ<secOmegaSuccZero) :
    let a := veblenWith G δ 0
    IsLeast {b : O | MixedHost R δ b} a ∧
      muVal R a=muBase 1 a ∧ muVal R a=mixedIndex a δ ∧
      lhVal a=mixedGrid R a δ+lhVal (logend δ) := by
  let a := veblenWith G δ 0
  have A : a<secOmegaSuccZero := veblen_landmark_below_first_diagonal D
  have P : δ<a := arithmetic_before_diagonal_is_proper δ D
  have H : MixedHost R δ a := (exact_mixed_host_sets_through_first_diagonal hR D A.le).2 ⟨0,rfl⟩
  have L : IsLeast {b : O | MixedHost R δ b} a := ⟨H,fun b Q=>by
    rcases le_or_gt a b with Y|Y
    · exact Y
    · obtain ⟨i,I⟩ := (exact_mixed_host_sets_through_first_diagonal hR D (Y.trans A).le).1 Q
      exact ((isNormal_veblenWith G_normal δ).monotone (zero_le : (0:O) ≤ i)).trans_eq I⟩
  obtain ⟨N,T⟩ := exact_mixed_native_mu_wall_at_every_branch_position_before_diagonal hR W D A.le
    (omega0_pos.trans (W.trans_lt P))
  have S : secOmegaSuccZero<smallVeblenOrdinal := secOmegaSuccZero_eq_V.trans_lt
    (secOmegaSucc_lt_svo (omega0_pos.trans omega_lt_svo))
  refine ⟨L,N.trans (mixed_point_repaired_mu P (A.trans S)).symm,N,?_⟩
  simpa only [←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree,
    RnWilken2006Veblen.logend_zero,add_zero] using T

#print axioms exact_mixed_host_sets_through_first_diagonal
#print axioms exact_mixed_native_mu_wall_at_every_branch_position_before_diagonal
#print axioms all_mixed_first_hosts_and_repaired_mu_before_first_diagonal
end
end LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalConsequences
