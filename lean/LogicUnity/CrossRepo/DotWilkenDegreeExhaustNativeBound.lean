import LogicUnity.CrossRepo.DotWilkenDegreeExhaustCaps

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustNativeBound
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

theorem cube_seed_below_degree {a : O} (E : IsEps a) {N : ℕ} (NB : 2 ≤ N) :
    ackExp a+2 < degreeFactor a (N+1) := by
  have T : (2:O) < ackExp a := ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).trans_le
    ((mul_one a).symm.trans_le (mul_le_mul_right (one_lt_of_eps E).le a))
  have U : ackExp a+ackExp a ≤ headExp a a :=
    (Ordinal.mul_two (ackExp a)).symm.trans_le (mul_le_mul_right
      (((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)).le) _)
  exact (((add_lt_add_iff_left _).2 T).trans_le U).trans_le
    ((factor_three E).symm.trans_le (degree_factor_mono E (Nat.succ_le_succ NB)))

theorem degree_width_before {R : Rows} (hR : presents (· ≤ 2) false R)
    {a e : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) {N : ℕ} (NB : 2 ≤ N)
    (Cut : ackQ a ≤ muVal R a) (U : e < degreeFactor a (N+1)) (NT : (ω:O)^e < muVal R a) :
    powerCap R a e ≤ a*degreeFactor a (N+1) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  rcases lt_or_ge e (ackExp a) with B|B
  · have Q : (ω:O)^ackExp a < muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Cut
    exact ((powerCap_strict hR AA E B Q).le.trans_eq (ack_cap_previous hR AA E Cut)).trans
      (mul_le_mul_right (cube_seed_below_degree E NB).le a)
  · obtain ⟨T⟩ := finite_cell_every_high E B U
    rw [T.exp_eq] at NT ⊢
    rw [finite_cell_nonterminal hR AA E T.floor T.base_lt T.limit T.m T.residual_lt
      (finite_cell_wall_equation T) _ T.pos_tail_lt NT]
    exact mul_le_mul_right (width_stays_below_cut E (one_le_two.trans NB) U T).le _

theorem degree_grid_before {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ p j : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) {N : ℕ} (NB : 2 ≤ N)
    (Low : ackQ a ≤ muVal R a) (Small : muVal R a < (ω:O)^degreeFactor a (N+1))
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ) (J : p=nuVal R a ξ+kappaVal R a*j) :
    j < degreeFactor a (N+1) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U : u < degreeFactor a (N+1) := F.lt_iff_lt.1 (M.symm.trans_lt Small)
  have G : ackExp a+1 ≤ u := F.le_iff_le.1 (Low.trans_eq M)
  have Ap := a1.pos
  rcases Q.lt_or_eq with NT|T
  · have W : nuWidth R a ξ ≤ a*degreeFactor a (N+1) := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai] at L
        rw [nuVal_zero hR a1 AA ai] at L
        have W0 := add_left_cancel L
        rw [W0,K]
        simpa only [mul_one] using mul_le_mul_right
          (one_le_iff_pos.2 (degree_factor_pos a (N+1))) a
      obtain ⟨e,F0,W⟩ := cOuter_nonterminal_width hR AH E NT XP
      have eU : e < u := F.lt_iff_lt.1 ((F0.trans_lt NT).trans_eq M)
      exact W.trans_le (degree_width_before hR AH E NB Low (eU.trans U) (F0.trans_lt NT))
    rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT,J,K] at B
    exact (mul_lt_mul_iff_right₀ Ap).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))
  obtain ⟨C⟩ := finite_cell_every_high E (le_self_add.trans G) U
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
  exact ((mul_lt_mul_iff_right₀ Ap).1 (L.trans_lt Up)).trans (width_stays_below_cut E (one_le_two.trans NB) U C)

#print axioms degree_grid_before
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustNativeBound
