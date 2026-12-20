import LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapNativeWall
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreePaired
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteTernaryRepairedWalls

namespace LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapRepairedWall
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeTernaryFinite
open Wilken2021W22Witness (UpperClosed theta0_data)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor singletonScope
  singleton_square_kappa_depth)
open Wilken2021W211KappaPrincipalRays (public_same_principal_band_sum public_kappa_finite_ray)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W87CheckedTrackingOperands (ValidKappa)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state local_kappa_at_stack_base)
open Wilken2021W129AllSegmentWideInitial (stack_base_cap)
open RnTernaryVeblen (tveb tveb_eq_V sec sec_lt_phiOmega00 phiOmega00_le_valueIndex_chain2
  omega0_opow_tveb)
open DotWilkenBridgeSuccessorDegreeReverse DotWilkenBridgeSuccessorDegreePaired
open DotWilkenHeight
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeMarkedNativeCut DotWilkenBridgeNativeCellFold
open HeightThetaGammaZero (theta_std_two_one_Omega1)
open HeightThetaSvo (poly poly_cons poly_nil omega0_lt_Ω₁ bigTheta_std_two_three_one
  poly_lt_opow_omega Ω₁_pos)
open WilkenBridgeFiniteArityVeblenMu (V_exact_theta)

open DotWilkenBridgeOrdinaryGapDegreeLandmarks DotWilkenBridgeFirstArithmeticDegreeAfter
open DotWilkenBridgeOrdinaryGapNativeWall
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenBridgeBeforeFirstRestartBranch (ordinary_G_branch_cycle_limit_wilken)
open DotWilkenBridgePolyPhase (phase phase_power exponent_lt_corridor)
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeHighStarts (nuVal_power_exact_through_first_cycles)
open DotWilkenBridgeFirstRestartSolved DotWilkenBridgeTransfiniteOrdinaryAdvance
open WilkenBridgeFullBelowBHO DotWilkenBridgeArithmeticDegreeClosure
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2000000

theorem finite_phase_lambda_total {a : O} (E : IsEps a) (H : a≤towerID 1)
    (n : Nat) (Lam : lambdaOp stdΩ (baseΩ a) a=a*(a*((n+1:Nat):O))) :
    (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total=
      a*(a*((n+1:Nat):O)+1) := by
  let b := a * a
  let c := b * ((n+1:ℕ):O)
  let S := singletonScope a E (eps_first_sector_bho_inf H)
  have hlam : lambdaOp stdΩ (baseΩ a) a = c := by
    simpa only [c,mul_assoc,b] using Lam
  have C : S.stack.cap = c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = c
    rw [primary_floor, baseΩ_one, hlam]
  have ap := (one_lt_of_eps E).pos
  have bp : 0 < b := mul_pos ap ap
  have Pa : IsAddPrincipal a := epsP₁₉ E
  have Pb : IsAddPrincipal b := eval_mul_principal Pa Pa
  have cin : c < infOp a := by
    have I := lt_infOp (.inr E)
    have F := epsMult₁₉ (opow_infOp (.inr E))
    have Pinf := epsP₁₉ (opow_infOp (.inr E))
    exact F.1 (F.1 I I) ((natCast_lt_omega0 _).trans ((omega0_le_of_opow_self E).trans_lt I))
  have valOf {x : O} (hx : x ≤ c) : ValidKappa [a] x :=
    Or.inr ⟨S, by simp, Or.inl ⟨by change x ≤ S.stack.cap; rwa [C], hx.trans_lt cin⟩⟩
  have hb_le_c : b ≤ c := by
    have h1 : b ≤ b * ((n+1:ℕ):O) := by
      nth_rw 1 [← mul_one b]
      exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) b
    exact h1
  have Bsq := singleton_square_kappa_depth E H (show b ≤ S.stack.cap by rwa [C])
  have a_lt_b : a < b := by
    simpa only [mul_one] using ((isNormal_mul_right ap).strictMono (one_lt_of_eps E) : a * 1 < a * a)
  have a_abs_b : a + b = b := Pb.1.add_eq_right a_lt_b
  have hc0 : c = b * ((n+1:ℕ):O) := rfl
  have calcPair (j : ℕ) (J : j ≤ n) :
      trackingPair [a] (b * ((j+1:ℕ):O)) = (b * ((j+1:ℕ):O), a) := by
    induction j with
    | zero => simpa using Bsq
    | succ j IH =>
      have Cj : b * ((j+1+1:ℕ):O) ≤ c := by
        rw [hc0]
        exact mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ J) b
      have sum : b + b * ((j+1:ℕ):O) = b * ((j+1+1:ℕ):O) := by
        calc
          b + b * ((j+1:ℕ):O) = b * (1 + ((j+1:ℕ):O)) := by rw [mul_add, mul_one]
          _ = b * ((j+1+1:ℕ):O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
      have ad : a + b * ((j+1:ℕ):O) = b * ((j+1:ℕ):O) := by
        rw [show j+1 = 1 + j by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          ← add_assoc, a_abs_b]
      have F := public_same_principal_band_sum Pb (mul_pos bp (by exact_mod_cast Nat.succ_pos j))
        (sum.trans_lt ((isNormal_mul_right bp).strictMono (natCast_lt_omega0 _)))
        (valOf (sum.trans_le Cj))
      rw [← sum, F, Bsq, IH ((Nat.le_succ j).trans J)]
      simp only [Pair.total]
      rw [add_assoc, ad]
  change (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total = _
  rw [hlam, hc0, calcPair n le_rfl]
  simp only [Pair.total]
  rw [mul_add,mul_one,mul_assoc]

theorem first_degree_lambda_in_ordinary_gap {i : O} (P : G (i+1)<point) (n : Nat) :
    let a := sec (n+1) (G i+1)
    lambdaOp stdΩ (baseΩ a) a=a*(a*((n+1:Nat):O)) := by
  let t := G i
  let a := sec (n+1) (t+1)
  let Δ := card1*(card1*((n+1:Nat):O))
  have E := DotWilkenBridgePolyDerivative.positive_section_epsilon n (t+1)
  have T := (G_normal.strictMono (lt_add_one i)).trans P
  have U := (next_section_inside_any_ordinary_gap i n).2.trans P
  have wΩ : (ω:O)<card1 := omega0_lt_Ω₁
  have TW := (T.trans point_lt_BHO).trans (towerID_lt_W 1)
  have tΩ := TW.trans (oneInf_lt stdLadder)
  have aW := (U.trans point_lt_BHO).trans (towerID_lt_W 1)
  have hT0 := isTheta0_of_eps_lt_oneInf E aW
  have A : degreeTheta (n+1) t=a := degree_theta_after_any_ordinary_cycle_eq_next_section P n
  have DD : card1∣Δ := dvd_mul_right _ _
  have Dom : degreeArg (n+1) t<thetaLimSup stdΩ 1 := by
    let l : List O := [((n+1:Nat):O),0]
    have C : ∀ x∈l,x<card1 := by
      intro x X
      simp only [l,List.mem_cons,List.not_mem_nil,or_false] at X
      rcases X with rfl|rfl
      · exact (natCast_lt_omega0 _).trans wΩ
      · exact stdLadder.pos 1
    have repr : poly l t=degreeArg (n+1) t := by
      simp [l,poly_cons,HeightThetaSvo.poly_allzero,opow_one,mul_assoc,degreeArg]
    have D := (poly_lt_opow_omega C tΩ).trans ((isNormal_opow
      (one_lt_omega0.trans wΩ)).strictMono wΩ)
    have D' := D.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
    exact repr ▸ D'.trans_le (Ordinal.le_iSup (fun m=>thetaSup stdΩ (m+2) 1) 0)
  have Arg : arg0 stdΩ a=Δ+t := by
    rw [←A,degreeTheta,arg0_thetaLim stdLadder Dom]
    rfl
  have Split := lvl_split0 stdLadder DD tΩ
  have D0 : argD stdΩ a=Δ := by
    change lvl stdΩ 0 (arg0 stdΩ a)=Δ
    rw [Arg]; exact Split.1
  have E0 : argE stdΩ a=t := by
    change arg0 stdΩ a%card1=t
    rw [Arg]; exact Split.2
  have DP : 0<Δ := mul_pos (stdLadder.pos 1)
    (mul_pos (stdLadder.pos 1) (by exact_mod_cast Nat.succ_pos n))
  have DN : argD stdΩ a≠0 := D0.trans_ne DP.ne'
  have SP : IsSupPt stdΩ (argD stdΩ a) (argE stdΩ a) := by
    rw [D0,E0]
    intro z Z
    have J := arithmetic_degreeTheta_inside_cycle (G_eps i) TW
      (ordinary_G_branch_cycle_limit_wilken T).ge Z (Nat.succ_pos n)
    exact J.2.1.le
  have Z := zetaDeg_eq_zero_iff.2 (.inl SP)
  let L := baseLadder (.inr E)
  have Repaired := (paired_first_degrees_in_every_ordinary_gap RnWilken313.presents_rows P n).2.2.2
  change lambdaOp stdΩ (baseΩ a) a=_
  rw [(lemma_3_14a stdLadder L (baseΩ_zero a) hT0 DN).2,Z,add_zero]
  have M : muOp stdΩ (baseΩ a) a=(ω:O)^(a*((n+1:Nat):O)+1) := by
    simpa only [muBase,baseΩ_one] using Repaired.trans (phase_power E (n+1) 1)
  rw [M]
  have H := wilken_rho_cycle_ordinal E n (one_lt_of_eps E)
    (mu_log_pow (a*((n+1:Nat):O)+1))
  simpa only [Ordinal.sub_self,add_zero] using H

theorem four_way_agreement_at_first_degree_in_ordinary_gap {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (P : G (i+1)<point) (n : Nat) :
    let a := sec (n+1) (G i+1)
    kappaVal R a=fixedOps.kappa [] a ∧ muVal R a=muBase 1 a ∧
      (∀ j≤muVal R a,nuVal R a j=fixedOps.nu [a] j) ∧
      lhVal a=(trackingPair [] a).total := by
  let a := sec (n+1) (G i+1)
  have E := DotWilkenBridgePolyDerivative.positive_section_epsilon n (G i+1)
  have aP := (next_section_inside_any_ordinary_gap i n).2.trans P
  have AB := aP.trans point_lt_BHO
  have B := aP.trans_eq (first_strict_native_restart_eq_arithmetic hR).symm
  have AH := B.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨_,_,M,Q⟩ := paired_first_degrees_in_every_ordinary_gap hR P n
  have N (j : O) (J : j≤muVal R a) :=
    native_repaired_nu_entire_common_domain hR aA E AB.le K j J (J.trans_eq M)
  have ηL := (exponent_lt_corridor E (n+1) (one_lt_of_eps E)).le
  have ηP : 0<a*((n+1:Nat):O)+1 := (lt_add_one _).bot_lt
  have Power : (ω:O)^(a*((n+1:Nat):O)+1)=muVal R a :=
    (phase_power E (n+1) 1).symm.trans (M.trans Q).symm
  have Value := nuVal_power_exact_through_first_cycles hR aA E ηL ηP Power.le
  rw [Power,K] at Value
  have MU1 : (1:O)<muBase 1 a := by
    have X : (ω:O)^(0:O)<(ω:O)^(a*((n+1:Nat):O)+1) :=
      (isNormal_opow one_lt_omega0).strictMono ηP
    have V : (1:O)<muVal R a := by simpa only [opow_zero,Power] using X
    exact V.trans_eq M
  have Lam := finite_phase_lambda_total E AB.le n (first_degree_lambda_in_ordinary_gap P n)
  have AA : a+a*muVal R a=a*muVal R a := by
    have H : (1:O)+muVal R a=muVal R a := by
      rw [←Power]
      exact (isPrincipal_add_omega0_opow _).add_eq_right (MU1.trans_eq M.symm |>.trans_eq Power.symm)
    calc
      a+a*muVal R a=a*(1+muVal R a) := by rw [mul_add,mul_one]
      _=a*muVal R a := by rw [H]
  have Wall := global_epsilon_wall_formula E (eps_first_sector_bho_inf AB.le) MU1
  rw [←M,←N _ le_rfl,Value,Lam,first_sector_epsilon_grid_identity E AB.le,←add_assoc,AA] at Wall
  have Native := (native_wall_at_first_ordinary_gap_degree hR P n).1
  rw [cutGrid,K,Value] at Native
  exact ⟨K.trans (first_sector_epsilon_grid_identity E AB.le).symm,M,N,Native.trans Wall.symm⟩

#print axioms first_degree_lambda_in_ordinary_gap
#print axioms four_way_agreement_at_first_degree_in_ordinary_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryGapRepairedWall
