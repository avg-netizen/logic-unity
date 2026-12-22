import LogicUnity.CrossRepo.DotWilkenShiftedDegreeAligned
import LogicUnity.CrossRepo.DotWilkenDegreeExhaustCaps

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeBound
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits DotWilkenDegreeExhaustCaps
open DotWilkenQuinaryVertexRead (factor_two factor_three)
open DotWilkenMixedLeadingGeometry (headExp)
open DotWilkenMixedLeadingWidth
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open DotWilkenCubeOuterBound (cOuter_nonterminal_width)
open DotWilkenBridgePowerCapBaseChange
noncomputable section
set_option maxHeartbeats 10000000


open DotWilkenShiftedDegreeAligned

theorem ack_room_below_aligned {a G : O} (E : IsEps a) (GA : a∣G) (L : ackExp a < G) :
    ackExp a+2 ≤ G := by
  obtain ⟨j,J⟩ := GA
  have ap := (one_lt_of_eps E).pos
  have K : a < j := (mul_lt_mul_iff_right₀ ap).1 (L.trans_eq J)
  have T : a*a+a ≤ G := by
    rw [J,←mul_add_one]
    exact mul_le_mul_right (add_one_le_of_lt K) a
  exact ((add_le_add_iff_left _).2
    (((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).le)).trans T

theorem aligned_width_before {R : Rows} (hR : presents (· ≤ 2) false R)
    {a G e : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) {N : ℕ} (Bound : G ≤ degreeFactor a (N+1)) (GA : a∣G) (Floor : ackExp a < G)
    (Cut : ackQ a ≤ muVal R a) (U : e < G) (NT : (ω:O)^e < muVal R a) :
    powerCap R a e ≤ a*G := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  rcases lt_or_ge e (ackExp a) with B|B
  · have Q : (ω:O)^ackExp a < muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Cut
    exact ((powerCap_strict hR AA E B Q).le.trans_eq (ack_cap_previous hR AA E Cut)).trans
      (mul_le_mul_right (ack_room_below_aligned E GA Floor) a)
  · obtain ⟨T,Pa⟩ := finite_cell_every_high_aligned E B (U.trans_le Bound)
    rw [T.exp_eq] at NT ⊢
    rw [finite_cell_nonterminal hR AA E T.floor T.base_lt T.limit T.m T.residual_lt
      (finite_cell_wall_equation T) _ T.pos_tail_lt NT]
    exact mul_le_mul_right (finite_cell_width_le_aligned E T Pa GA U).le _

theorem aligned_grid_before {R : Rows} (hR : presents (· ≤ 2) false R)
    {a G ξ p j : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) {N : ℕ} (Bound : G ≤ degreeFactor a (N+1)) (GA : a∣G) (Floor : ackExp a < G)
    (Low : ackQ a ≤ muVal R a) (Small : muVal R a < (ω:O)^G)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ) (J : p=nuVal R a ξ+kappaVal R a*j) :
    j < G := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U : u < G := F.lt_iff_lt.1 (M.symm.trans_lt Small)
  have H0 : ackExp a+1 ≤ u := F.le_iff_le.1 (Low.trans_eq M)
  have Ap := a1.pos
  rcases Q.lt_or_eq with NT|T
  · have W : nuWidth R a ξ ≤ a*G := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai] at L
        rw [nuVal_zero hR a1 AA ai] at L
        have W0 := add_left_cancel L
        rw [W0,K]
        simpa only [mul_one] using mul_le_mul_right
          (one_le_iff_pos.2 (Floor.bot_lt)) a
      obtain ⟨e,F0,W⟩ := cOuter_nonterminal_width hR AH E NT XP
      have eU : e < u := F.lt_iff_lt.1 ((F0.trans_lt NT).trans_eq M)
      exact W.trans_le (aligned_width_before hR AH E Bound GA Floor Low (eU.trans U) (F0.trans_lt NT))
    rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT,J,K] at B
    exact (mul_lt_mul_iff_right₀ Ap).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))
  obtain ⟨C,Pa⟩ := finite_cell_every_high_aligned E (le_self_add.trans H0) (U.trans_le Bound)
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add Ap,kappaVal_zero hR,add_zero,J]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
  change a*j ≤ lowerChart R a (nuVal R a ξ) (lhVal a) at L
  rw [T,M] at L
  change a*j ≤ terminalCap R a u at L
  rw [C.exp_eq] at L
  have Up := (finite_cell_terminal_bounds hR AA E C.floor C.base_lt C.limit C.m C.residual_lt
    (finite_cell_wall_equation C) C.pos_tail_lt (M.trans (congrArg ((ω:O)^·) C.exp_eq))).2
  exact ((mul_lt_mul_iff_right₀ Ap).1 (L.trans_lt Up)).trans (finite_cell_width_le_aligned E C Pa GA U)

#print axioms aligned_grid_before
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeBound
