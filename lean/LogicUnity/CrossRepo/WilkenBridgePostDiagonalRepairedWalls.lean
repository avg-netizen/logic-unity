import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalEarly
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import R1Calculator

namespace LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open HeightThetaSvo hiding O
open DotWilkenBridgeSecondTowerTheta (Ω)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeRankedCapRaw (cutExp)
open HeightStopsTerminalCaps (nextEps)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total
  repaired_diagonal_local_total)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power
  repaired_singleton_grid_and_small_tail)
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalComparison
open DotWilkenBridgePostDiagonalEarly
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps
  secOmegaSucc_lt_svo secOmegaSucc_finite_wilken_mu)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy
  all_eps_below_BHO_succ_zero_zeta_wall_le)
open Wilken2021W22Witness
open AnswerCoreFirstChainThreshold
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private erased_tail_evaluates_globally empty_tracking_zero_total from
  LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 5500000

/-! ### Section 1: Exact `argD`, `argE`, `zetaDeg`, and `lambdaOp` at `postLandmark n = φ(ω+1, n, 0)` -/

theorem postLandmark_lt_towerID_one (n : ℕ) : postLandmark n < towerID 1 := by
  have WS : postLandmark n < smallVeblenOrdinal :=
    secOmegaSucc_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  rw [towerID_eq_thetaSup]
  exact WS.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem postLandmark_lt_nativeChainIndex_one (n : ℕ) : postLandmark n < nativeChainIndex 1 := by
  rw [HeightChainUpper.host]
  exact postLandmark_lt_towerID_one n

/-- Exact repaired-Wilken `argD`, `argE = 0`, `zetaDeg = 0`, and `lambdaOp` at every
post-diagonal finite landmark `postLandmark n = φ(ω + 1, n, 0)` (`n : ℕ`). -/
theorem repaired_post_landmark_lambda (n : ℕ) :
    let a := postLandmark n
    argD stdΩ a = postArg n ∧ argE stdΩ a = 0 ∧ zetaDeg stdΩ a = 0 ∧
      lambdaOp stdΩ (baseΩ a) a = a * (diagonalExp a + (n : O)) := by
  intro a
  have E : IsEps a := secOmegaSucc_eps (n : O)
  have B : a < towerID 1 := postLandmark_lt_towerID_one n
  have AI : a < infOp 1 := eps_first_sector_bho_inf B.le
  have Dom : postArg n < thetaSup stdΩ 2 1 := post_arg_domain n
  have DLim : postArg n < thetaLimSup stdΩ 1 :=
    Dom.trans_le (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 2) 1) 0)
  have Θ : thetaLim stdΩ 0 (postArg n) = a := post_arg_theta n
  have Div : Ω ∣ postArg n := dvd_mul_right Ω _
  have AD : argD stdΩ a = postArg n := by
    rw [← Θ]
    simpa only [add_zero] using (theta0_argD stdLadder (s := 0) (d := postArg n)
      (by simpa only [add_zero] using DLim) Div Ω₁_pos)
  have AE : argE stdΩ a = 0 := by
    rw [← Θ, argE, arg0_thetaLim stdLadder DLim, Ordinal.mod_eq_zero_of_dvd Div]
  have Z : zetaDeg stdΩ a = 0 := by simp [zetaDeg, AE, logend]
  have N : argD stdΩ a ≠ 0 := by
    rw [AD, postArg]
    have hpos : (0 : O) < Ω * ω + Ω + (n : O) :=
      (Ω₁_pos.trans_le le_add_self).trans_le le_self_add
    exact (mul_pos Ω₁_pos hpos).ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have hM0 : muBase 1 a = postPower a n :=
    (secOmegaSucc_finite_wilken_mu n).trans (post_power_equation E n).symm
  have MU : muOp stdΩ (baseΩ a) a = postPower a n := by
    simpa only [muBase, baseΩ_one] using hM0
  have v : (ω : O) ∣ a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  have W : (ω : O) ∣ diagonalExp a := dvd_add (dvd_mul_of_dvd_left v _) v
  have C : chi (baseΩ a) (diagonalExp a) = 1 := by
    rw [diagonalExp, cutExp, chi_add (baseLadder (.inr E)) _ (one_lt_of_eps E).pos.ne']
    have J := (chi_Omega0 (Ω := baseΩ a))
    rw [baseΩ_zero] at J
    exact J
  have L : lambdaOp stdΩ (baseΩ a) a = a * (diagonalExp a + (n : O)) := by
    rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2, Z, add_zero, MU,
      rhoOp_eq (k := n + 1) W (by rw [postPower, postExp, mu_log_pow,
        Nat.cast_succ, add_assoc]), C, Nat.add_sub_cancel, baseΩ_zero]
  exact ⟨AD, AE, Z, L⟩


/-! ### Section 2: Exact Local Tracking Totals on Finite and Transfinite Post-Diagonal Grids -/

/-- Unconditional local tracking total on `a * (n + 1) + r` (`n : ℕ`, `r < a`) with no prior-wall
hypothesis on `< a`. -/
theorem repaired_singleton_mul_nat_add_tail_total {a r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (n : ℕ) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a) (X : s.x = a * ((n : O) + 1) + r) :
    (localCountableFix s).total = a * ((n : O) + 1) + (trackingPair [] r).total := by
  have ap : 0 < a := (one_lt_of_eps E).pos
  have Ea : (ω : O) ^ a = a := E
  have Ea1 : (ω : O) ^ (a + 1) = a * ω := by rw [opow_add_one, Ea]
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one] at X ⊢
    rcases eq_zero_or_pos r with rfl | RP
    · rw [add_zero] at X
      rw [empty_tracking_zero_total, add_zero, repaired_singleton_base E AH s S X, Pair.total,
        add_zero]
    · have Q : s.x = (ω : O) ^ a + r := by rw [Ea, X]
      have U : s.x < (ω : O) ^ (a + 1) := by
        rw [Ea1, X]
        have h2 : a + r < a * 2 := by
          rw [Ordinal.mul_two]
          exact (add_lt_add_iff_left a).2 RA
        exact h2.trans ((isNormal_mul_right ap).strictMono
          (by simpa only [Nat.cast_two] using natCast_lt_omega0 2))
      exact local_sum_of_head_power s RP Q U
        (fun t T Y => by
          rw [repaired_singleton_base E AH t (T.trans S) (Y.trans Ea), Pair.total, add_zero])
        (fun t T Y =>
          (congrArg Pair.total (erased_tail_evaluates_globally E AH t (T.trans S) (Y.trans_lt RA))).trans
            (congrArg (fun w : O => (trackingPair [] w).total) Y))
  | succ m IH =>
    have h1m : (1 : O) + ((m : O) + 1) = ((m + 1 : ℕ) : O) + 1 := by
      exact_mod_cast (by omega : 1 + (m + 1) = (m + 1) + 1)
    let q : O := a * ((m : O) + 1) + r
    have QP : 0 < q := (mul_pos ap (lt_add_one (m : O)).bot_lt).trans_le le_self_add
    have Q : s.x = (ω : O) ^ a + q := by
      rw [Ea, X, ← h1m, mul_add, mul_one, add_assoc]
    have U : s.x < (ω : O) ^ (a + 1) := by
      rw [Ea1, X]
      have hlt1 : a * (((m + 1 : ℕ) : O) + 1) + r < a * ((((m + 1 : ℕ) : O) + 1) + 1) := by
        conv_rhs => rw [mul_add_one]
        exact (add_lt_add_iff_left _).2 RA
      have hfin : ((((m + 1 : ℕ) : O) + 1) + 1) < ω := by
        have hcast : ((((m + 1 : ℕ) : O) + 1) + 1) = (((m + 3 : ℕ) : O)) := by
          exact_mod_cast (by omega : (m + 1) + 1 + 1 = m + 3)
        rw [hcast]
        exact natCast_lt_omega0 (m + 3)
      exact hlt1.trans ((isNormal_mul_right ap).strictMono hfin)
    have H := local_sum_of_head_power s QP Q U
      (fun t T Y => by
        rw [repaired_singleton_base E AH t (T.trans S) (Y.trans Ea), Pair.total, add_zero])
      (fun t T Y => IH t (T.trans S) Y)
    have hA : a + a * ((m : O) + 1) = a * (((m + 1 : ℕ) : O) + 1) := by
      conv_rhs => rw [← h1m, mul_add, mul_one]
    change (localCountableFix s).total = a + (a * ((m : O) + 1) + (trackingPair [] r).total) at H
    rw [H, ← add_assoc, hA]

/-- Unconditional local tracking total on every finite post-diagonal grid point
`a * (diagonalExp a + n) + r` (`n : ℕ`, `r < a`). The `+ a` from the diagonal `a * a` survives
and increments the coefficient from `diagonalExp a + n` to `postExp a n = diagonalExp a + n + 1`. -/
theorem repaired_post_finite_grid_total {a r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (n : ℕ) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a)
    (X : s.x = a * (diagonalExp a + (n : O)) + r) :
    (localCountableFix s).total = a * postExp a n + (trackingPair [] r).total := by
  let p : O := a * (a * ω)
  let u : O := a * (n : O) + r
  let q : O := a * a + u
  have ap : 0 < a := (one_lt_of_eps E).pos
  have Ea : (ω : O) ^ a = a := E
  have P : (ω : O) ^ (a + (a + 1)) = p := by rw [opow_add, opow_add_one, Ea]
  have AA : (ω : O) ^ (a + a) = a * a := by rw [opow_add, Ea]
  have uLtAA : u < a * a := by
    have h1 : u < a * ((n : O) + 1) := by
      rw [mul_add_one]
      exact (add_lt_add_iff_left _).2 RA
    have h2 : ((n : O) + 1) < ω := by
      rw [← Nat.cast_succ]
      exact natCast_lt_omega0 (n + 1)
    exact h1.trans ((isNormal_mul_right ap).strictMono
      (h2.trans_le (omega0_le_of_opow_self E)))
  have qLtP : q < p := by
    have h1 : q < (a * a) * 2 := by
      rw [Ordinal.mul_two]
      exact (add_lt_add_iff_left _).2 uLtAA
    have h2 : (a * a) * 2 < (a * a) * ω :=
      (isNormal_mul_right (mul_pos ap ap)).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    simpa only [p, mul_assoc] using h1.trans h2
  have XP : s.x = (ω : O) ^ (a + (a + 1)) + q := by
    rw [P, X, diagonalExp, cutExp, mul_add, mul_add]
    simp only [p, q, u, add_assoc]
  have QP : 0 < q := (mul_pos ap ap).trans_le le_self_add
  have U1 : s.x < (ω : O) ^ (a + (a + 1) + 1) := by
    rw [XP, opow_add_one, P]
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have hL : p + p ≤ p * ω := by rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le p
    exact ((add_lt_add_iff_left _).2 qLtP).trans_le hL
  have hTailQ : ∀ t : State primaryBlock, t.stack = s.stack → t.x = q →
      (localCountableFix t).total = a * a + a * ((n : O) + 1) + (trackingPair [] r).total := by
    intro t T Y
    rcases eq_zero_or_pos u with hu0 | huP
    · have hr0 : r = 0 := by
        rcases eq_zero_or_pos r with rfl | hrP
        · rfl
        · exfalso; exact (hrP.trans_le le_add_self).ne' hu0
      have hn0 : n = 0 := by
        cases n with
        | zero => rfl
        | succ m =>
          exfalso
          have hpos : (0 : O) < a * ((m + 1 : ℕ) : O) :=
            mul_pos ap (by exact_mod_cast Nat.succ_pos m)
          exact (hpos.trans_le le_self_add).ne' hu0
      subst hr0 hn0
      dsimp only [q] at Y
      rw [hu0, add_zero] at Y
      rw [relative_diagonal_principal_tracking_total E AH t (T.trans S) Y,
        Nat.cast_zero, zero_add, mul_one, empty_tracking_zero_total, add_zero]
    · have YP : t.x = (ω : O) ^ (a + a) + u := by rw [AA, Y]
      have U2 : t.x < (ω : O) ^ (a + a + 1) := by
        rw [YP, opow_add_one, AA]
        have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
        have hL : a * a + a * a ≤ (a * a) * ω := by
          rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * a)
        exact ((add_lt_add_iff_left _).2 uLtAA).trans_le hL
      have hU : ∀ w : State primaryBlock, w.stack = t.stack → w.x = u →
          (localCountableFix w).total = a * (n : O) + (trackingPair [] r).total := by
        intro w W Z
        cases n with
        | zero =>
          simp only [u, Nat.cast_zero, mul_zero, zero_add] at Z ⊢
          exact (congrArg Pair.total
            (erased_tail_evaluates_globally E AH w (W.trans (T.trans S)) (Z.trans_lt RA))).trans
            (congrArg (fun v : O => (trackingPair [] v).total) Z)
        | succ m =>
          have Z' : w.x = a * ((m : O) + 1) + r := by simpa only [u, Nat.cast_succ] using Z
          simpa only [Nat.cast_succ] using
            repaired_singleton_mul_nat_add_tail_total E AH m RA w (W.trans (T.trans S)) Z'
      have H2 := local_sum_of_head_power t huP YP U2
        (fun w W Z => relative_diagonal_principal_tracking_total E AH w (W.trans (T.trans S))
          (Z.trans AA))
        hU
      have h1n : (1 : O) + (n : O) = (n : O) + 1 := by exact_mod_cast Nat.add_comm 1 n
      have hAn : a + a * (n : O) = a * ((n : O) + 1) := by rw [← h1n, mul_add, mul_one]
      rw [H2, add_assoc (a * a), ← add_assoc a, hAn, ← add_assoc]
  have Total := local_sum_of_head_power s QP XP U1
    (fun t T Y => congrArg Pair.total (base_grid_pair E AH t (T.trans S) (Y.trans P)))
    hTailQ
  have AAP : IsPrincipal (· + ·) (a * a) := by
    rw [← AA]; exact isPrincipal_add_omega0_opow _
  have B : a + 1 < a * a := by
    have L : a + 1 < a * 2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    exact L.trans ((isNormal_mul_right ap).strictMono (h2.trans_le (omega0_le_of_opow_self E)))
  rw [Total, Pair.total]
  change p + (a + 1) + (a * a + a * ((n : O) + 1) + (trackingPair [] r).total) = _
  rw [add_assoc p, add_assoc (a * a), ← add_assoc (a + 1) (a * a), AAP.add_eq_right B,
    postExp, diagonalExp, cutExp, add_assoc (a * ω + a)]
  simp only [p, mul_add, add_assoc]

/-- Local tracking total on transfinite post-diagonal grid points `a * (diagonalExp a + δ) + r`
(`ω ≤ δ < a`, `r < a`) under the prior-wall hypothesis `∀ β < a, (trackingPair [] β).total < a`.
In contrast to the finite case `n < ω`, the `+ a` from the diagonal `a * a` is absorbed into
`a * δ`, and the residual tail `(trackingPair [] (logend δ)).total` appears. -/
theorem repaired_post_transfinite_grid_total {a δ r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (W : ω ≤ δ) (D : δ < a) (RA : r < a)
    (Prior : ∀ β < a, (trackingPair [] β).total < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a)
    (X : s.x = a * (diagonalExp a + δ) + r) :
    (localCountableFix s).total =
      a * (diagonalExp a + δ) + (trackingPair [] (logend δ)).total + (trackingPair [] r).total := by
  let p : O := a * (a * ω)
  let u : O := a * δ + r
  let q : O := a * a + u
  have ap : 0 < a := (one_lt_of_eps E).pos
  have DP : 0 < δ := omega0_pos.trans_le W
  have Ea : (ω : O) ^ a = a := E
  have P : (ω : O) ^ (a + (a + 1)) = p := by rw [opow_add, opow_add_one, Ea]
  have AA : (ω : O) ^ (a + a) = a * a := by rw [opow_add, Ea]
  have uLtAA : u < a * a :=
    (((add_lt_add_iff_left _).2 RA).trans_eq (mul_add_one _ _).symm).trans
      ((isNormal_mul_right ap).strictMono ((NativeMuFirstLevel.eps_limit E ap).add_one_lt D))
  have qLtP : q < p := by
    have h1 : q < (a * a) * 2 := by
      rw [Ordinal.mul_two]
      exact (add_lt_add_iff_left _).2 uLtAA
    have h2 : (a * a) * 2 < (a * a) * ω :=
      (isNormal_mul_right (mul_pos ap ap)).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    simpa only [p, mul_assoc] using h1.trans h2
  have XP : s.x = (ω : O) ^ (a + (a + 1)) + q := by
    rw [P, X, diagonalExp, cutExp, mul_add, mul_add]
    simp only [p, q, u, add_assoc]
  have QP : 0 < q := (mul_pos ap ap).trans_le le_self_add
  have uP : 0 < u := (mul_pos ap DP).trans_le le_self_add
  have U1 : s.x < (ω : O) ^ (a + (a + 1) + 1) := by
    rw [XP, opow_add_one, P]
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have hL : p + p ≤ p * ω := by rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le p
    exact ((add_lt_add_iff_left _).2 qLtP).trans_le hL
  have hTailQ : ∀ t : State primaryBlock, t.stack = s.stack → t.x = q →
      (localCountableFix t).total =
        a * a + a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total := by
    intro t T Y
    have YP : t.x = (ω : O) ^ (a + a) + u := by rw [AA, Y]
    have U2 : t.x < (ω : O) ^ (a + a + 1) := by
      rw [YP, opow_add_one, AA]
      have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
      have hL : a * a + a * a ≤ (a * a) * ω := by
        rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * a)
      exact ((add_lt_add_iff_left _).2 uLtAA).trans_le hL
    have H2 := local_sum_of_head_power t uP YP U2
      (fun w WZ Z => relative_diagonal_principal_tracking_total E AH w (WZ.trans (T.trans S))
        (Z.trans AA))
      (fun w WZ Z => repaired_singleton_grid_and_small_tail E AH Prior δ D r RA DP w
        (WZ.trans (T.trans S)) Z)
    have hAbsA : a + a * δ = a * δ := by
      have hAW : IsPrincipal (· + ·) (a * ω) := by
        rw [← show (ω : O) ^ (a + 1) = a * ω by rw [opow_add_one, Ea]]
        exact isPrincipal_add_omega0_opow _
      have hAlt : a < a * ω := by
        simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
      obtain ⟨z, Z⟩ := exists_add_of_le W
      rw [Z, mul_add, ← add_assoc, hAW.add_eq_right hAlt]
    rw [H2]
    simp only [add_assoc, ← add_assoc a (a * δ), hAbsA]
  have Total := local_sum_of_head_power s QP XP U1
    (fun t T Y => congrArg Pair.total (base_grid_pair E AH t (T.trans S) (Y.trans P)))
    hTailQ
  have AAP : IsPrincipal (· + ·) (a * a) := by
    rw [← AA]; exact isPrincipal_add_omega0_opow _
  have B : a + 1 < a * a := by
    have L : a + 1 < a * 2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    exact L.trans ((isNormal_mul_right ap).strictMono (h2.trans_le (omega0_le_of_opow_self E)))
  rw [Total, Pair.total]
  change p + (a + 1) + (a * a + a * δ + (trackingPair [] (logend δ)).total +
    (trackingPair [] r).total) = _
  rw [add_assoc p, add_assoc (a * a), add_assoc (a * a), ← add_assoc (a + 1) (a * a),
    AAP.add_eq_right B, diagonalExp, cutExp, mul_add, mul_add]
  simp only [p, add_assoc]


/-! ### Section 3: Exact Repaired-Wilken Global Walls, Unconditional Bridge, and Sharp Dichotomy -/

/-- Exact repaired-Wilken global wall at every post-diagonal finite landmark
`postLandmark n = φ(ω + 1, n, 0)` (`n : ℕ`):
`(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postExp a n`. -/
theorem repaired_post_landmark_global_wall (n : ℕ) :
    let a := postLandmark n
    (trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postExp a n := by
  intro a
  have E : IsEps a := secOmegaSucc_eps (n : O)
  have B : a < towerID 1 := postLandmark_lt_towerID_one n
  have I : a < infOp 1 := eps_first_sector_bho_inf B.le
  let T := singletonScope a E I
  let l := lambdaOp stdΩ (baseΩ a) a
  have Cap : T.stack.cap = l := by
    rw [show T.stack.cap = lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a from rfl,
      DotWilkenBridgeLowKappaLinear.primary_floor, baseΩ_one]
  have inside : l < infOp a := by
    simpa only [l, baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I
  let s : State primaryBlock := ⟨T.stack, l, T.legal, Cap.ge, inside⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] l = localCountableFix s at F
  have hLam : s.x = a * (diagonalExp a + (n : O)) + 0 := by
    rw [add_zero]
    exact (repaired_post_landmark_lambda n).2.2.2
  have Loc : (localCountableFix s).total = a * postExp a n := by
    have h := repaired_post_finite_grid_total E B.le n (one_lt_of_eps E).pos s rfl hLam
    rwa [empty_tracking_zero_total, add_zero] at h
  have MU : muBase 1 a = postPower a n :=
    (secOmegaSucc_finite_wilken_mu n).trans (post_power_equation E n).symm
  have Lo : 1 < muBase 1 a := by
    rw [MU, postPower]
    exact one_lt_opow.2 ⟨one_lt_omega0, (lt_add_one (diagonalExp a + (n : O))).bot_lt.ne'⟩
  have U : muBase 1 a < nextEps a :=
    HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E B
  have P : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
    repaired_principal_nu_next_epsilon E B.le (muBase_principal 1 a) Lo le_rfl U.le T
      (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a + a * muBase 1 a = a * muBase 1 a := by
    rw [← show a * (1 + muBase 1 a) = a + a * muBase 1 a by rw [mul_add, mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  rw [global_epsilon_wall_formula E I Lo, first_sector_epsilon_grid_identity E B.le, P,
    ← add_assoc, AB, show lambdaOp stdΩ (baseΩ a) a = l from rfl, F, Loc]

/-- Unconditional native/repaired-Wilken bridge at every post-diagonal finite landmark
`postLandmark n = φ(ω + 1, n, 0)` (`n : ℕ`), including exact equality of the repaired wall with
`postCrest R a n`, divisibility by `a`, the unconditional lower bound `(trackingPair [] a).total ≤ lhVal a`,
and the cell-level agreement/discrepancy characterization. -/
theorem post_landmark_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let a := postLandmark n
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postPower a n ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (trackingPair [] a).total = postCrest R a n ∧
    (trackingPair [] a).total % a = 0 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have E : IsEps a := secOmegaSucc_eps (n : O)
  have B : a < towerID 1 := postLandmark_lt_towerID_one n
  obtain ⟨hK, hKW, hMuLe, hMuLt, hNu, _, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR B E
  have hMU : muBase 1 a = postPower a n :=
    (secOmegaSucc_finite_wilken_mu n).trans (post_power_equation E n).symm
  have hZeta : zetaDeg stdΩ a = 0 := (repaired_post_landmark_lambda n).2.2.1
  have hNotLim : ¬ IsSuccLimit (logend (muBase 1 a)) := by
    have hlog : logend (muBase 1 a) = postExp a n := by
      rw [hMU, postPower]
      apply (isNormal_opow one_lt_omega0).strictMono.injective
      exact opow_logend_of_principal (isPrincipal_add_omega0_opow _) (opow_ne_zero _ omega0_pos.ne')
    rw [hlog, postExp]
    exact Order.not_isSuccLimit_succ _
  obtain ⟨hMod, hWallLe⟩ := all_eps_below_BHO_succ_zero_zeta_wall_le hR B E hZeta hNotLim
  have hWallEq : (trackingPair [] a).total = postCrest R a n := by
    rw [repaired_post_landmark_global_wall n, postCrest, ← hMU, hNu (muBase 1 a) le_rfl]
  exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hWallEq, hMod, hWallLe, hDivIff, hAddIff,
    hStrictIff, hStrictLt⟩

/-- **Sharp Agreement / Strict-Discrepancy Dichotomy at the Least Native Host of Every Positive
Finite Mode `n > 0`:** at the least epsilon `a ≤ nativeChainIndex 1` realizing `postPower a n ≤ muVal R a`,
we have `secOmegaSuccZero < a ≤ postLandmark n`, `muVal R a = postPower a n`, `lhVal a = postCrest R a n`,
and an exact dichotomy:
- if `a = postLandmark n`, full 4-way agreement (`kappa`, `mu`, `nu`, and exact wall `lhVal a = (trackingPair [] a).total`) holds;
- if `a < postLandmark n`, native `mu` strictly exceeds `muBase 1 a` and `lhVal a` exceeds the
  repaired-Wilken wall by at least a full `a`-cell (`(trackingPair [] a).total + a ≤ lhVal a`). -/
theorem first_post_mode_full_repaired_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} (NP : 0 < n) :
    ∃ a, IsLeast {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postPower b n ≤ muVal R b} a ∧
      secOmegaSuccZero < a ∧ a ≤ postLandmark n ∧
      muVal R a = postPower a n ∧ lhVal a = postCrest R a n ∧
      (a = postLandmark n →
        kappaVal R a = fixedOps.kappa [] a ∧
        muVal R a = muBase 1 a ∧
        (∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j) ∧
        lhVal a = (trackingPair [] a).total) ∧
      (a < postLandmark n →
        muBase 1 a < muVal R a ∧
        (trackingPair [] a).total + a ≤ lhVal a ∧
        (trackingPair [] a).total < lhVal a) := by
  obtain ⟨a, hL, hLe, hMu, hWall, hEqMu, hLtMu⟩ :=
    first_post_mode_arithmetic_location_or_mismatch hR NP
  have hGtDiag : secOmegaSuccZero < a :=
    positive_post_mode_cannot_occur_at_or_before_diagonal hR NP hL.1.1 hL.1.2.1 hL.1.2.2
  have hLtBHO : a < towerID 1 := hLe.trans_lt (postLandmark_lt_towerID_one n)
  obtain ⟨hK, _, _, _, hNu, _, _, _, hStrictIff, hStrictLt⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR hLtBHO hL.1.2.1
  refine ⟨a, hL, hGtDiag, hLe, hMu, hWall, ?_, ?_⟩
  · intro hEq
    have hMuEq : muVal R a = muBase 1 a := hEqMu hEq
    have hNuAll : ∀ j ≤ muVal R a, nuVal R a j = fixedOps.nu [a] j := fun j hj =>
      hNu j (hj.trans_eq hMuEq)
    have hWallEq : lhVal a = (trackingPair [] a).total := by
      have hBr := (post_landmark_native_repaired_bridge hR n).2.2.2.2.2.2.1
      rw [hWall, hEq, hBr]
    exact ⟨hK, hMuEq, hNuAll, hWallEq⟩
  · intro hLt
    have hMuGt : muBase 1 a < muVal R a := hLtMu hLt
    exact ⟨hMuGt, hStrictIff.1 hMuGt, hStrictLt hMuGt⟩

/-- **Five-Way Exact Equivalence at the Least Native Host of Mode `n > 0`:**
at the least epsilon `a ≤ nativeChainIndex 1` realizing `postPower a n ≤ muVal R a`, the five
conditions `a = postLandmark n`, `muVal R a = muBase 1 a`, `lhVal a = (trackingPair [] a).total`,
`lhVal a / a = (trackingPair [] a).total / a`, and `lhVal a < (trackingPair [] a).total + a`
are all equivalent. -/
theorem first_post_mode_exact_wall_tfae {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} (NP : 0 < n) {a : O}
    (hL : IsLeast {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postPower b n ≤ muVal R b} a) :
    (a = postLandmark n ↔ muVal R a = muBase 1 a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a = (trackingPair [] a).total) ∧
    (lhVal a = (trackingPair [] a).total ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (lhVal a / a = (trackingPair [] a).total / a ↔ lhVal a < (trackingPair [] a).total + a) := by
  obtain ⟨a', hL', _, hLe', _, _, hAgree, hDisagree⟩ :=
    first_post_mode_full_repaired_dichotomy hR NP
  have haEq : a = a' := le_antisymm (hL.2 hL'.1) (hL'.2 hL.1)
  subst haEq
  have hLtBHO : a < towerID 1 := hLe'.trans_lt (postLandmark_lt_towerID_one n)
  obtain ⟨_, _, _, _, _, _, hDivIff, hAddIff, _, _⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR hLtBHO hL.1.2.1
  have h12 : a = postLandmark n ↔ muVal R a = muBase 1 a := by
    constructor
    · intro hEq; exact (hAgree hEq).2.1
    · intro hMuEq
      rcases hLe'.lt_or_eq with hLt | hEq
      · exact False.elim ((hDisagree hLt).1.ne' hMuEq)
      · exact hEq
  have h23 : muVal R a = muBase 1 a ↔ lhVal a = (trackingPair [] a).total := by
    constructor
    · intro hMuEq; exact (hAgree (h12.2 hMuEq)).2.2.2
    · intro hWallEq
      exact hDivIff.2 (congrArg (· / a) hWallEq)
  have h34 : lhVal a = (trackingPair [] a).total ↔ lhVal a / a = (trackingPair [] a).total / a :=
    h23.symm.trans hDivIff
  have h45 : lhVal a / a = (trackingPair [] a).total / a ↔ lhVal a < (trackingPair [] a).total + a :=
    hDivIff.symm.trans hAddIff
  exact ⟨h12, h23, h34, h45⟩

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def nFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def nFive : ONote := ONote.oadd ONote.zero 5 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := ONote.oadd nOne 1 nTwo
private def nOmegaPlus3 : ONote := ONote.oadd nOne 1 nThree
private def nOmegaPlus4 : ONote := ONote.oadd nOne 1 nFour
private def nPowOmegaPlus1 : ONote := ONote.oadd nOmegaPlus1 1 ONote.zero
private def nPowOmegaPlus1End : ONote := ONote.oadd nOmegaPlus1 1 nOmegaPlus2
private def nPowOmegaPlus2 : ONote := ONote.oadd nOmegaPlus2 1 ONote.zero
private def nPowOmegaPlus2End : ONote := ONote.oadd nOmegaPlus2 1 nOmegaPlus3
private def nPowOmegaPlus3 : ONote := ONote.oadd nOmegaPlus3 1 ONote.zero
private def nPowOmegaPlus3End : ONote := ONote.oadd nOmegaPlus3 1 nOmegaPlus4
private def nPowOmegaPlus4 : ONote := ONote.oadd nOmegaPlus4 1 ONote.zero
private def nPowOmegaPlus4End : ONote := ONote.oadd nOmegaPlus4 1 (ONote.oadd nOne 1 nFive)

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`. -/
theorem r1_post_diag_pow_omega_plus_1 :
    endpoint nPowOmegaPlus1 = nPowOmegaPlus1End ∧
      intervalCheck ⟨nPowOmegaPlus1, by decide⟩ ⟨nPowOmegaPlus1End, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω + 2)) = ω ^ (ω + 2) + ω + 3`. -/
theorem r1_post_diag_pow_omega_plus_2 :
    endpoint nPowOmegaPlus2 = nPowOmegaPlus2End ∧
      intervalCheck ⟨nPowOmegaPlus2, by decide⟩ ⟨nPowOmegaPlus2End, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω + 3)) = ω ^ (ω + 3) + ω + 4`. -/
theorem r1_post_diag_pow_omega_plus_3 :
    endpoint nPowOmegaPlus3 = nPowOmegaPlus3End ∧
      intervalCheck ⟨nPowOmegaPlus3, by decide⟩ ⟨nPowOmegaPlus3End, by decide⟩ = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω ^ (ω + 4)) = ω ^ (ω + 4) + ω + 5`. -/
theorem r1_post_diag_pow_omega_plus_4 :
    endpoint nPowOmegaPlus4 = nPowOmegaPlus4End ∧
      intervalCheck ⟨nPowOmegaPlus4, by decide⟩ ⟨nPowOmegaPlus4End, by decide⟩ = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.postLandmark_lt_towerID_one
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.postLandmark_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.repaired_post_landmark_lambda
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.repaired_singleton_mul_nat_add_tail_total
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.repaired_post_finite_grid_total
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.repaired_post_transfinite_grid_total
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.repaired_post_landmark_global_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.post_landmark_native_repaired_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.first_post_mode_full_repaired_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.first_post_mode_exact_wall_tfae
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.r1_post_diag_pow_omega_plus_1
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.r1_post_diag_pow_omega_plus_2
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.r1_post_diag_pow_omega_plus_3
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls.r1_post_diag_pow_omega_plus_4
