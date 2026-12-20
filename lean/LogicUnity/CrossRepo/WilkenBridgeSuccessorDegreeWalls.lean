import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreePaired
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteTernaryRepairedWalls

namespace LogicUnity.CrossRepo.WilkenBridgeSuccessorDegreeWalls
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
open DotWilkenBridgeTernaryCutoffExact DotWilkenBridgeDisjointRank
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeMarkedNativeCut DotWilkenBridgeNativeCellFold
open HeightThetaGammaZero (theta_std_two_one_Omega1)
open HeightThetaSvo (poly poly_cons poly_nil omega0_lt_Ω₁ bigTheta_std_two_three_one
  poly_lt_opow_omega Ω₁_pos)
open WilkenBridgeFiniteArityVeblenMu (V_exact_theta)

noncomputable section
set_option maxHeartbeats 2000000

/-! ### 1. Exact `lambdaOp` at `a = φ(n+1, k, 0)` -/

private theorem poly_pair_eq (n k : ℕ) :
    poly [((n+1:ℕ):O), (k:O)] 0 = stdΩ 1 ^ (2:O) * ((n+1:ℕ):O) + stdΩ 1 * (k:O) := by
  simp [poly_cons, poly_nil, one_add_one_eq_two, opow_one, add_zero]

private theorem upperClosed_poly_pair (n k : ℕ) :
    UpperClosed stdΩ 0 (poly [((n+1:ℕ):O), (k:O)] 0) := by
  have B : stdΩ 1 < Wilken2021.dom stdΩ 2 1 := by
    rw [Wilken2021.dom, if_neg (by decide : ¬ 1 + 1 < (2:ℕ))]
    exact stdLadder.lt_succ 1
  have K := (thetaLim_eq_of_lt_dom stdLadder (by decide : (1:ℕ) < 2) B).trans
    theta_std_two_one_Omega1
  have C2 : UpperClosed stdΩ 0 (stdΩ 1 ^ (2:O)) := by
    rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one, ← K]
    exact .theta (by decide) ((stdLadder.lt_succ 1).trans (Omega_lt_thetaLimSup stdLadder 1))
      (UpperClosed.omega stdLadder (by decide))
  have C1 : UpperClosed stdΩ 0 (stdΩ 1) := UpperClosed.omega stdLadder (by decide)
  have M2 (m : ℕ) : UpperClosed stdΩ 0 (stdΩ 1 ^ (2:O) * (m:O)) := by
    induction m with
    | zero => rw [Nat.cast_zero, mul_zero]; exact .small zero_le
    | succ m ih => rw [Nat.cast_succ, mul_add_one]; exact .sum ih C2
  have M1 (m : ℕ) : UpperClosed stdΩ 0 (stdΩ 1 * (m:O)) := by
    induction m with
    | zero => rw [Nat.cast_zero, mul_zero]; exact .small zero_le
    | succ m ih => rw [Nat.cast_succ, mul_add_one]; exact .sum ih C1
  rw [poly_pair_eq]
  exact .sum (M2 (n + 1)) (M1 k)

theorem finite_successor_level_lambda_exact (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    lambdaOp stdΩ (baseΩ a) a = a * (a * ((n+1:ℕ):O) + (k:O)) := by
  let a := tveb (n+1) (k:O) 0
  let d := poly [((n+1:ℕ):O), (k:O)] 0
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have a1 : (1:O) < a := one_lt_of_eps E
  have H_bho : a ≤ towerID 1 := (finite_ternary_vessel_lt_tau n k).le.trans
    DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have aI : a < oneInf stdΩ := by
    have I := eps_first_sector_bho_inf H_bho
    rwa [infOp_one] at I
  have aΩ : a < stdΩ 1 := aI.trans (oneInf_lt stdLadder)
  have hV : a = FiniteArityVeblen.V (ω ^ ·) [((n+1:ℕ):O), (k:O)] 0 := tveb_eq_V (n+1) _ _
  have hcoeff : ∀ c ∈ [((n+1:ℕ):O), (k:O)], c < a := by
    intro c hc
    have hω : (ω:O) ≤ a := omega0_le_of_opow_self E
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact (natCast_lt_omega0 (n+1)).trans_le hω
    · rcases List.mem_singleton.1 hc' with rfl
      exact (natCast_lt_omega0 k).trans_le hω
  have htheta : theta stdΩ 2 0 d = a := by
    have h := V_exact_theta [((n+1:ℕ):O), (k:O)] (hV ▸ E) (hV ▸ aΩ) (fun c hc => hV ▸ hcoeff c hc)
    exact h.trans hV.symm
  have hd_lt_opow : d < stdΩ 1 ^ stdΩ 1 :=
    (poly_lt_opow_omega (fun c hc => (hcoeff c hc).trans aΩ) Ω₁_pos).trans
      ((isNormal_opow (stdLadder.one_lt 0)).strictMono omega0_lt_Ω₁)
  have hd_sup2 : d < thetaSup stdΩ 2 1 :=
    hd_lt_opow.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)
  have dd : d < thetaLimSup stdΩ 1 :=
    hd_sup2.trans_le (Ordinal.le_iSup (fun m => thetaSup stdΩ (m+2) 1) 0)
  have hthetaLim : thetaLim stdΩ 0 d = a := by
    rw [thetaLim_eq stdLadder (by decide) hd_sup2, htheta]
  have hT0 : IsTheta0 stdΩ a := by
    have H := (theta0_data stdLadder dd ((upperClosed_poly_pair n k).tlimZero stdLadder)).1
    rwa [hthetaLim] at H
  have hd_dvd : stdΩ 1 ∣ d := by
    change stdΩ 1 ∣ poly [((n+1:ℕ):O), (k:O)] 0
    rw [poly_pair_eq]
    have h1 : stdΩ 1 ∣ stdΩ 1 ^ (2:O) * ((n+1:ℕ):O) := by
      rw [show (2:O) = 1 + 1 by norm_num, opow_add, opow_one, mul_assoc]
      exact dvd_mul_right _ _
    exact dvd_add h1 (dvd_mul_right _ _)
  have harg0 : arg0 stdΩ a = d := by
    rw [← hthetaLim, arg0_thetaLim stdLadder dd]
  have hzarg : arg0 stdΩ a % stdΩ 1 = 0 := by
    rw [harg0]
    exact (Ordinal.dvd_iff_mod_eq_zero).1 hd_dvd
  have hargD : argD stdΩ a = d := by
    change lvl stdΩ 0 (arg0 stdΩ a) = d
    rw [harg0]
    have U := lvl_split0 stdLadder (Δ:=d) (η:=0) hd_dvd (stdLadder.pos 1)
    simpa only [add_zero] using U.1
  have hnz : argD stdΩ a ≠ 0 := by
    rw [hargD]
    change poly [((n+1:ℕ):O), (k:O)] 0 ≠ 0
    rw [poly_pair_eq]
    have hp : (0:O) < stdΩ 1 ^ (2:O) * ((n+1:ℕ):O) :=
      mul_pos (opow_pos _ (stdLadder.pos 1)) (by exact_mod_cast Nat.succ_pos n)
    intro hz
    exact hp.ne' (add_eq_zero_iff.1 hz).1
  have hz : zetaDeg stdΩ a = 0 := zetaDeg_eq_zero_iff.2 (.inr (.inl hzarg))
  let L := baseLadder (.inr E)
  change lambdaOp stdΩ (baseΩ a) a = _
  rw [(lemma_3_14a stdLadder L (baseΩ_zero a) hT0 hnz).2, hz, add_zero]
  have M : muOp stdΩ (baseΩ a) a = (ω:O) ^ (a * ((n+1:ℕ):O) + ((k+1:ℕ):O)) := by
    simpa only [muBase, baseΩ_one] using finite_successor_level_wilken_mu n k
  rw [M]
  have hend : logend ((ω:O) ^ (a * ((n+1:ℕ):O) + ((k+1:ℕ):O))) =
      a * ((n+1:ℕ):O) + ((k+1:ℕ):O) := mu_log_pow _
  have hsb : ((k+1:ℕ):O) < a := (natCast_lt_omega0 (k+1)).trans_le (omega0_le_of_opow_self E)
  have T := wilken_rho_cycle_ordinal E n hsb hend
  have hsub : ((k+1:ℕ):O) - 1 = (k:O) := by
    rw [show (1:O) = ((1:ℕ):O) by simp, ← Ordinal.natCast_sub, Nat.add_sub_cancel]
  rwa [hsub] at T


/-! ### 2. Repaired Wilken `trackingPair` on `lambdaOp` at `a = φ(n+1, k, 0)` -/

private theorem same_scope_base_pair {a : O} (A : IsEps a) (H : a ≤ DotWilkenHeight.towerID 1) :
    trackingPair [a] a = (a, 0) := by
  let S := singletonScope a A (eps_first_sector_bho_inf H)
  let s : State primaryBlock := ⟨S.stack, a, S.legal, stack_base_cap S.legal, lt_infOp (.inr A)⟩
  have E := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] a = localCountableFix s at E
  rw [E]
  apply Prod.ext
  · have K := local_kappa_at_stack_base S.stack S.legal (by change [a] ≠ []; simp) A
    change (localCountableFix s).1 = Wilken2021W26PrincipalComponents.eval [a] at K
    exact K.trans ((DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval
      (epsP₁₉ A) (eps_first_sector_bho_inf H)).symm.trans (first_sector_epsilon_grid_identity A H))
  · rw [localCountableFix, localFix_unfold, repairedBody, body]
    have P : s.x = a := rfl
    have B : s.stack.base = a := rfl
    simp [selectPlan, P, B, epsP₁₉ A, (one_lt_of_eps A).pos.ne']

theorem finite_successor_level_repaired_lambda_total (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total =
      a * (a * ((n+1:ℕ):O) + ((k+1:ℕ):O)) := by
  let a := tveb (n+1) (k:O) 0
  let b := a * a
  let c := b * ((n+1:ℕ):O) + a * (k:O)
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have H : a ≤ towerID 1 := (finite_ternary_vessel_lt_tau n k).le.trans
    DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  let S := singletonScope a E (eps_first_sector_bho_inf H)
  have hlam : lambdaOp stdΩ (baseΩ a) a = c := by
    change lambdaOp stdΩ (baseΩ a) a = (a * a) * ((n+1:ℕ):O) + a * (k:O)
    rw [finite_successor_level_lambda_exact n k, mul_add, mul_assoc]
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
    exact Pinf.1
      (F.1 (F.1 I I) ((natCast_lt_omega0 _).trans ((omega0_le_of_opow_self E).trans_lt I)))
      (F.1 I ((natCast_lt_omega0 _).trans ((omega0_le_of_opow_self E).trans_lt I)))
  have valOf {x : O} (hx : x ≤ c) : ValidKappa [a] x :=
    Or.inr ⟨S, by simp, Or.inl ⟨by change x ≤ S.stack.cap; rwa [C], hx.trans_lt cin⟩⟩
  have hb_le_c : b ≤ c := by
    have h1 : b ≤ b * ((n+1:ℕ):O) := by
      nth_rw 1 [← mul_one b]
      exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) b
    exact h1.trans le_self_add
  have Bsq := singleton_square_kappa_depth E H (show b ≤ S.stack.cap by rwa [C])
  have a_lt_b : a < b := by
    simpa only [mul_one] using ((isNormal_mul_right ap).strictMono (one_lt_of_eps E) : a * 1 < a * a)
  have a_abs_b : a + b = b := Pb.1.add_eq_right a_lt_b
  cases k with
  | zero =>
    have hc0 : c = b * ((n+1:ℕ):O) := by simp [c]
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
    simp only [Pair.total, Nat.cast_zero, zero_add, Nat.cast_one]
    rw [mul_add, mul_one, mul_assoc]
    simp [a]
  | succ m =>
    have hray (r : ℕ) (hr : r ≤ m) :
        trackingPair [a] (a * ((r+1:ℕ):O)) = (a * ((r+1:ℕ):O), 0) := by
      induction r with
      | zero => simpa using same_scope_base_pair E H
      | succ r IH =>
        have hle : a * ((r+1+1:ℕ):O) ≤ c := by
          have h1 : a * ((r+1+1:ℕ):O) ≤ a * ((m+1:ℕ):O) :=
            mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ hr) a
          exact h1.trans le_add_self
        have sum : a + a * ((r+1:ℕ):O) = a * ((r+1+1:ℕ):O) := by
          calc
            a + a * ((r+1:ℕ):O) = a * (1 + ((r+1:ℕ):O)) := by rw [mul_add, mul_one]
            _ = a * ((r+1+1:ℕ):O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
        have F := public_same_principal_band_sum Pa (mul_pos ap (by exact_mod_cast Nat.succ_pos r))
          (sum.trans_lt ((isNormal_mul_right ap).strictMono (natCast_lt_omega0 _)))
          (valOf (sum.trans_le hle))
        rw [← sum, F, same_scope_base_pair E H, IH ((Nat.le_succ r).trans hr)]
        simp only [Pair.total, add_zero, sum]
    have htail : trackingPair [a] (a * ((m+1:ℕ):O)) = (a * ((m+1:ℕ):O), 0) := hray m le_rfl
    have htail_lt_b : a * ((m+1:ℕ):O) < b := by
      change a * ((m+1:ℕ):O) < a * a
      exact (isNormal_mul_right ap).strictMono ((natCast_lt_omega0 (m+1)).trans_le (omega0_le_of_opow_self E))
    have calcPair (j : ℕ) (J : j ≤ n) :
        trackingPair [a] (b * ((j+1:ℕ):O) + a * ((m+1:ℕ):O)) =
          (b * ((j+1:ℕ):O) + a * ((m+2:ℕ):O), 0) := by
      induction j with
      | zero =>
        have hle : b + a * ((m+1:ℕ):O) ≤ c := by
          have h1 : b ≤ b * ((n+1:ℕ):O) := by
            nth_rw 1 [← mul_one b]
            exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) b
          exact add_le_add_left h1 (a * ((m+1:ℕ):O))
        have hlt : b + a * ((m+1:ℕ):O) < b * ω := by
          have h1 : b + a * ((m+1:ℕ):O) < b + b := (add_lt_add_iff_left b).2 htail_lt_b
          have h2 : b + b = b * ((2:ℕ):O) := by
            rw [show ((2:ℕ):O) = 1 + 1 by norm_num, mul_add_one, mul_one]
          exact h1.trans (h2.trans_lt ((isNormal_mul_right bp).strictMono (natCast_lt_omega0 2)))
        have F := public_same_principal_band_sum Pb (mul_pos ap (by exact_mod_cast Nat.succ_pos m))
          hlt (valOf hle)
        have hsum_a : a + a * ((m+1:ℕ):O) = a * ((m+2:ℕ):O) := by
          calc
            a + a * ((m+1:ℕ):O) = a * (1 + ((m+1:ℕ):O)) := by rw [mul_add, mul_one]
            _ = a * ((m+2:ℕ):O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
        simp only [zero_add, Nat.cast_one, mul_one]
        rw [F, Bsq, htail]
        simp only [Pair.total]
        rw [add_assoc, hsum_a]
      | succ j IH =>
        have hle : b * ((j+1+1:ℕ):O) + a * ((m+1:ℕ):O) ≤ c :=
          add_le_add_left (mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ J) b) _
        have sum : b + (b * ((j+1:ℕ):O) + a * ((m+1:ℕ):O)) =
            b * ((j+1+1:ℕ):O) + a * ((m+1:ℕ):O) := by
          rw [← add_assoc]
          congr 1
          calc
            b + b * ((j+1:ℕ):O) = b * (1 + ((j+1:ℕ):O)) := by rw [mul_add, mul_one]
            _ = b * ((j+1+1:ℕ):O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
        have hlt : b + (b * ((j+1:ℕ):O) + a * ((m+1:ℕ):O)) < b * ω := by
          rw [sum]
          have h1 : b * ((j+1+1:ℕ):O) + a * ((m+1:ℕ):O) < b * ((j+1+1:ℕ):O) + b :=
            (add_lt_add_iff_left _).2 htail_lt_b
          have h2 : b * ((j+1+1:ℕ):O) + b = b * ((j+1+1+1:ℕ):O) := by
            rw [show ((j+1+1+1:ℕ):O) = ((j+1+1:ℕ):O) + 1 from Nat.cast_succ (j+1+1), mul_add_one]
          exact h1.trans (h2.trans_lt ((isNormal_mul_right bp).strictMono (natCast_lt_omega0 _)))
        have ad : a + (b * ((j+1:ℕ):O) + a * ((m+2:ℕ):O)) =
            b * ((j+1:ℕ):O) + a * ((m+2:ℕ):O) := by
          rw [← add_assoc]
          congr 1
          rw [show j+1 = 1 + j by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
            ← add_assoc, a_abs_b]
        have F := public_same_principal_band_sum Pb
          (add_pos_of_pos_of_nonneg (mul_pos bp (by exact_mod_cast Nat.succ_pos j)) zero_le)
          hlt (valOf (sum.trans_le hle))
        rw [← sum, F, Bsq, IH ((Nat.le_succ j).trans J)]
        simp only [Pair.total]
        rw [add_assoc, ad, ← add_assoc]
        apply Prod.ext
        · dsimp only
          congr 1
          change b + b * ((j+1:ℕ):O) = b * ((j+1+1:ℕ):O)
          calc
            b + b * ((j+1:ℕ):O) = b * (1 + ((j+1:ℕ):O)) := by rw [mul_add, mul_one]
            _ = b * ((j+1+1:ℕ):O) := by rw [← Nat.cast_one, ← Nat.cast_add]; congr 2; omega
        · rfl
    change (trackingPair [a] (lambdaOp stdΩ (baseΩ a) a)).total = _
    rw [hlam]
    change (trackingPair [a] (b * ((n+1:ℕ):O) + a * ((m+1:ℕ):O))).total = _
    rw [calcPair n le_rfl]
    simp only [Pair.total, add_zero]
    rw [mul_add, mul_assoc]

/-! ### 3. Exact native terminal wall at `a = φ(n+1, k, 0)` -/

private theorem patBase_nil_cover_support {R : Rows} {m : ℕ} :
    ∀ {k : ℕ} {c d : O}, PatBase R m .nil k c d →
      ∃ S : Finset O, c ∈ S ∧ d ∈ S ∧ (∀ x ∈ S, x ≤ d) ∧
        ∀ f, RnCarlsonIncompressible.IsCovering R S f → PatBase R m .nil k (f c) (f d)
  | 0, c, d, h => by
    simpa [PatSucc, PatLim] using Q.cover_support (by simpa [PatSucc, PatLim] using h)
  | k+1, c, d, ⟨⟨x, hx, hxd⟩, rcd⟩ => by
    obtain ⟨S, cS, xS, bS, FS⟩ := patBase_nil_cover_support hx
    let T := insert d S
    have ST : S ⊆ T := Finset.subset_insert d S
    have cT := ST cS
    have xT := ST xS
    have dT : d ∈ T := Finset.mem_insert_self d S
    refine ⟨T, cT, dT, ?_, ?_⟩
    · intro z zT
      rcases Finset.mem_insert.1 zT with rfl | zS
      · exact le_rfl
      · exact (bS z zS).trans hxd.le
    · intro f F
      exact ⟨⟨f x, FS f (F.mono_set ST), F.1 _ xT _ dT hxd⟩, F.2.2 _ cT _ dT rcd⟩

theorem finite_successor_level_native_wall_exact {R : Rows}
    (hR : presents (·≤2) false R) (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    let top := a * muVal R a + a * (a * ((n+1:ℕ):O) + ((k+1:ℕ):O))
    lhVal a = top ∧ lh2 R (nuVal R a (muVal R a)) = top := by
  let a := tveb (n+1) (k:O) 0
  let q := a * ((n+1:ℕ):O)
  let η := q + (k:O)
  let ξ := (ω:O) ^ (q + ((k+1:ℕ):O))
  have Ltau := finite_ternary_vessel_lt_tau n k
  have H1 := Ltau.trans_le phiOmega00_le_valueIndex_chain2
  have aA : a < A := H1.trans (nativeChainIndex_lt_A 1)
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have K : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H1.le E
  have M : muVal R a = ξ := finite_successor_level_exact_native_mu hR n k
  have X : (ω:O) ^ (η + 1) = ξ := by
    change (ω:O) ^ (q + (k:O) + 1) = (ω:O) ^ (q + ((k+1:ℕ):O))
    rw [Nat.cast_succ, add_assoc]
  have hη1 : η + 1 = q + ((k+1:ℕ):O) := by
    change q + (k:O) + 1 = q + ((k+1:ℕ):O)
    rw [Nat.cast_succ, add_assoc]
  have hq_lt : η < a * ω := by
    have hk : (k:O) < a := (natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self E)
    have h1 : q + (k:O) < a * ((n+1+1:ℕ):O) := by
      rw [show ((n+1+1:ℕ):O) = ((n+1:ℕ):O) + 1 from Nat.cast_succ (n+1), mul_add_one]
      exact (add_lt_add_iff_left _).2 hk
    exact h1.trans ((isNormal_mul_right ap).strictMono (natCast_lt_omega0 _))
  have hq1_le : q + ((k+1:ℕ):O) ≤ a * ω := by
    have hk : ((k+1:ℕ):O) < a := (natCast_lt_omega0 (k+1)).trans_le (omega0_le_of_opow_self E)
    have h1 : q + ((k+1:ℕ):O) < a * ((n+1+1:ℕ):O) := by
      rw [show ((n+1+1:ℕ):O) = ((n+1:ℕ):O) + 1 from Nat.cast_succ (n+1), mul_add_one]
      exact (add_lt_add_iff_left _).2 hk
    exact h1.le.trans ((isNormal_mul_right ap).monotone (natCast_lt_omega0 _).le)
  have hq1_pos : 0 < q + ((k+1:ℕ):O) :=
    add_pos_of_pos_of_nonneg (mul_pos ap (by exact_mod_cast Nat.succ_pos n)) zero_le
  have hN : (ω:O) ^ η < muVal R a :=
    ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one η)).trans_eq (X.trans M.symm)
  -- Exact nuVal R a (muVal R a) = a * muVal R a
  have hnu : nuVal R a (muVal R a) = a * muVal R a := by
    have U := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA E hq1_le
      hq1_pos M.ge
    rw [K] at U
    rw [M]
    exact U
  -- Lower bound: cutGrid R a ξ (q + (k+1)) ≤ lhVal a
  let gtop := cutGrid R a ξ (q + ((k+1:ℕ):O))
  have htop_eq : gtop = a * muVal R a + a * (q + ((k+1:ℕ):O)) := by
    change nuVal R a ξ + kappaVal R a * (q + ((k+1:ℕ):O)) = _
    rw [← M, hnu, K]
  have hlow : gtop ≤ lhVal a := by
    obtain ⟨r, _, U⟩ := successor_power_terminal_residue hR aA E (X.trans M.symm)
    rw [X, ← powerWidthIdx_mul hR aA E hN,
      mul_left_cancel₀ ap.ne' (powerCap_first_cycles hR aA E hq_lt hN), hη1] at U
    exact U.symm ▸ le_self_add
  -- Upper bound: lhVal a ≤ gtop via covering reflection on PatBase
  have hpat : PatBase R (n+1) .nil k (nuVal R a ξ) gtop :=
    power_supplies_disjoint_fan_then_successors hR aA E n k M.ge
  have hhigh : lhVal a ≤ gtop := by
    by_contra! strict
    obtain ⟨S, cS, dS, bS, FS⟩ := patBase_nil_cover_support hpat
    have hS_lt : ∀ x ∈ S, x < lhVal a := fun x hx => (bS x hx).trans_lt strict
    obtain ⟨f, hcov, hf_lt, _⟩ :=
      RnCarlsonIncompressible.covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 hS_lt
    have hpat' : PatBase R (n+1) .nil k (f (nuVal R a ξ)) (f gtop) := FS f hcov
    have hveb := veblen_le_patBase hR hpat'
    have hlvl : lvlOrd (n+1) .nil k = (k:O) := by simp [lvlOrd, val]
    rw [hlvl] at hveb
    have hlt_a : f (nuVal R a ξ) < a := (hf_lt (nuVal R a ξ) cS).trans_eq K
    exact hlt_a.not_ge hveb
  have hlh : lhVal a = gtop := hhigh.antisymm hlow
  -- Also lh2 R (nuVal R a (muVal R a)) = gtop
  have hrow : R 2 (nuVal R a ξ) gtop := by
    cases k with
    | zero => exact (by simpa [PatSucc, PatLim] using hpat : Q R (n+1) (nuVal R a ξ) gtop).rowTwo
    | succ m => exact hpat.2
  have hv_mem := (nuVal_mem_nuSet hR a1 aA ai (ξ := muVal R a) le_rfl).1
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = gtop := by
    have h1 : gtop ≤ lh2 R (nuVal R a (muVal R a)) :=
      (isLhK_two_lh2_of_mem_compI hR aA hv_mem).2 _ (M.symm ▸ hrow)
    have h2 : lh2 R (nuVal R a (muVal R a)) ≤ gtop :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai (ξ := muVal R a) le_rfl).2.1.trans hhigh
    exact h2.antisymm h1
  exact ⟨hlh.trans htop_eq, hlh2.trans htop_eq⟩

/-! ### 4. Full 4-way native/repaired-Wilken agreement at `a = φ(n+1, k, 0)` -/

theorem finite_successor_level_full_repaired_comparison {R : Rows}
    (hR : presents (·≤2) false R) (n k : ℕ) :
    let a := tveb (n+1) (k:O) 0
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    lh2 R (nuVal R a (muVal R a)) = lhVal a := by
  let a := tveb (n+1) (k:O) 0
  have Ltau := finite_ternary_vessel_lt_tau n k
  have H := Ltau.le.trans DotWilkenBridgePaperEnumeration.ternary_limit_lt_BHO.le
  have H1 := Ltau.trans_le phiOmega00_le_valueIndex_chain2
  have aA : a < A := H1.trans (nativeChainIndex_lt_A 1)
  have E : IsEps a := omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) 0
  have a1 := one_lt_of_eps E
  have ap := a1.pos
  obtain ⟨hK, hM, hN⟩ := finite_successor_level_native_wilken_kappa_mu_nu hR n k
  have K : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H1.le E
  have KF : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hP : (ω:O) ^ (a * ((n+1:ℕ):O) + ((k+1:ℕ):O)) = muBase 1 a :=
    (finite_successor_level_wilken_mu n k).symm
  have hL : a < muBase 1 a := by
    rw [← hP]
    apply E.symm.trans_lt
    apply (opow_lt_opow_iff_right one_lt_omega0).2
    have h1 : a ≤ a * ((n+1:ℕ):O) := by
      nth_rw 1 [← mul_one a]
      exact mul_le_mul_right (by exact_mod_cast Nat.succ_pos n) a
    exact lt_of_le_of_lt h1 (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos k))
  have hq1_le : a * ((n+1:ℕ):O) + ((k+1:ℕ):O) ≤ a * ω := by
    have hk : ((k+1:ℕ):O) < a := (natCast_lt_omega0 (k+1)).trans_le (omega0_le_of_opow_self E)
    have h1 : a * ((n+1:ℕ):O) + ((k+1:ℕ):O) < a * ((n+1+1:ℕ):O) := by
      rw [show ((n+1+1:ℕ):O) = ((n+1:ℕ):O) + 1 from Nat.cast_succ (n+1), mul_add_one]
      exact (add_lt_add_iff_left _).2 hk
    exact h1.le.trans ((isNormal_mul_right ap).monotone (natCast_lt_omega0 _).le)
  have hq1_pos : 0 < a * ((n+1:ℕ):O) + ((k+1:ℕ):O) :=
    add_pos_of_pos_of_nonneg (mul_pos ap (by exact_mod_cast Nat.succ_pos n)) zero_le
  have U := DotWilkenBridgeHighStarts.nuVal_power_exact_through_first_cycles hR aA E hq1_le
    hq1_pos (hP.trans_le hM.ge)
  rw [K, hP, ← hM] at U
  have AS : a + a * muVal R a = a * muVal R a := by
    calc
      a + a * muVal R a = a * (1 + muVal R a) := by rw [mul_add, mul_one]
      _ = a * muVal R a := by
        have Y : (1:O) < (ω:O) ^ (a * ((n+1:ℕ):O) + ((k+1:ℕ):O)) := (a1.trans hL).trans_eq hP.symm
        rw [hM, ← hP, (isPrincipal_add_omega0_opow _).add_eq_right Y]
  obtain ⟨hW, hW2⟩ := finite_successor_level_native_wall_exact hR n k
  refine ⟨hK, hM, hN, ?_, hW2.trans hW.symm⟩
  change lhVal a = (trackingPair [] a).total
  rw [DotWilkenBridgeGlobalWall.global_epsilon_wall_formula E (eps_first_sector_bho_inf H) (a1.trans hL),
    KF, ← hM, ← hN _ le_rfl, U, ← add_assoc, AS, finite_successor_level_repaired_lambda_total n k]
  exact hW

#print axioms finite_successor_level_lambda_exact
#print axioms finite_successor_level_repaired_lambda_total
#print axioms finite_successor_level_native_wall_exact
#print axioms finite_successor_level_full_repaired_comparison
end
end LogicUnity.CrossRepo.WilkenBridgeSuccessorDegreeWalls
