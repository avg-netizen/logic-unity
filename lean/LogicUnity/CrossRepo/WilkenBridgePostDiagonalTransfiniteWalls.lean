import LogicUnity.CrossRepo.WilkenBridgePostDiagonalRepairedWalls
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapRepaired
import R1Calculator

namespace LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open FiniteArityVeblen (V)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeRestartResidualArithmetic (base_grid_pair)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open HeightThetaSvo hiding O
open DotWilkenBridgeSecondTowerTheta (Ω)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgePowerCapBaseChange (terminal_limit_root_wall)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeDiagonalCapRepaired (relative_diagonal_principal_tracking_total)
open DotWilkenBridgeLimitCapRepaired (omega_grid_pair)
open DotWilkenBridgeMixedBranchLocal (local_sum_of_head_power)
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalComparison
open DotWilkenBridgePostDiagonalEarly DotWilkenBridgePostDiagonalTransfinite
open WilkenBridgePostDiagonalRepairedWalls
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSucc_eps
  secOmegaSucc_exact_theta secOmegaSucc_lt_svo secOmegaSucc_ge_omega_wilken_mu
  poly_two_zero IT_add_lt_base)
open WilkenBridgeAllEpsBelowBHOWalls (all_eps_below_BHO_wall_grid_dichotomy
  all_eps_below_BHO_succ_zero_zeta_wall_le)
open WilkenBridgeRelativeGammaZero (thetaLim_one_Omega1_of_ladder)
open Wilken2021W22Witness
open AnswerCoreFirstChainThreshold
open private omega_lt_svo omega_dvd_Omega IT_Omega_mul_omega_add_Omega from
  LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private starLim_zero_Omega1_sq_of_ladder from
  LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero
open private d d_expr from LogicUnity.CrossRepo.DotWilkenBridgeFirstRestartUpper
open private restrPrefix from LogicUnity.CrossRepo.Wilken2021MuNormal
open private erased_tail_evaluates_globally empty_tracking_zero_total from
  LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 5500000

/-! ### Section 1: Transfinite Post-Diagonal Landmarks `φ(ω + 1, δ, 0)` and Exact `argD`/`lambdaOp`/`muBase 1` -/

def postTransfiniteLandmark (δ : O) : O := V (ω ^ ·) [ω + 1, δ] 0

def postTransfiniteArg (δ : O) : O := Ω * (Ω * ω + Ω + δ)

theorem postTransfiniteLandmark_eq_postLandmark (n : ℕ) :
    postTransfiniteLandmark (n : O) = postLandmark n := rfl

theorem postTransfiniteLandmark_eps (δ : O) : IsEps (postTransfiniteLandmark δ) :=
  secOmegaSucc_eps δ

theorem postTransfiniteLandmark_lt_svo {δ : O} (hδ : δ < smallVeblenOrdinal) :
    postTransfiniteLandmark δ < smallVeblenOrdinal :=
  secOmegaSucc_lt_svo hδ

theorem postTransfiniteLandmark_lt_towerID_one {δ : O} (hδ : δ < smallVeblenOrdinal) :
    postTransfiniteLandmark δ < towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact (postTransfiniteLandmark_lt_svo hδ).trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem postTransfiniteLandmark_lt_nativeChainIndex_one {δ : O} (hδ : δ < smallVeblenOrdinal) :
    postTransfiniteLandmark δ < nativeChainIndex 1 := by
  rw [HeightChainUpper.host]
  exact postTransfiniteLandmark_lt_towerID_one hδ

theorem postTransfiniteArg_poly (δ : O) : postTransfiniteArg δ = poly [ω + 1, δ] 0 := by
  rw [poly_two_zero]
  simp only [postTransfiniteArg, show (2 : O) = 1 + 1 from one_add_one_eq_two.symm,
    opow_add, opow_one, mul_add, mul_one, mul_assoc]

theorem postTransfiniteArg_domain {δ : O} (hδ : δ < Ω) :
    postTransfiniteArg δ < thetaSup stdΩ 2 1 := by
  rw [postTransfiniteArg_poly]
  have C : ∀ c ∈ ([ω + 1, δ] : List O), c < Ω := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact stdLadder.add_one_lt omega0_lt_Ω₁
    · exact hδ
  have P := (poly_lt_opow_omega C Ω₁_pos).trans ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact P.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n := 2) (j := 1) stdLadder (by decide) 3)

theorem postTransfiniteArg_theta {δ : O} (hδ : δ < postTransfiniteLandmark δ)
    (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    thetaLim stdΩ 0 (postTransfiniteArg δ) = postTransfiniteLandmark δ := by
  have hδΩ : δ < Ω := hδ.trans (hsvo.trans svo_lt_Ω₁)
  rw [thetaLim_eq stdLadder (by decide) (postTransfiniteArg_domain hδΩ),
    postTransfiniteArg_poly, poly_two_zero]
  exact secOmegaSucc_exact_theta hδ hsvo

private theorem omega0_lt_of_eps {a : O} (E : IsEps a) : ω < a :=
  (omega0_le_of_opow_self E).lt_of_ne fun h => by
    rw [← h] at E
    unfold IsEps at E
    exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne' (by simpa only [opow_one] using E)

theorem postMixedIndex_eq_pow {a δ : O} (E : IsEps a) :
    postMixedIndex a δ = a ^ (ω + 1) * (ω : O) ^ δ := by
  rw [postMixedIndex, postMixedExp, cutExp, ← add_assoc, opow_add,
    show a * ω + a = diagonalExp a from rfl]
  change diagonalPower a * (ω : O) ^ δ = a ^ (ω + 1) * (ω : O) ^ δ
  rw [diagonal_power_eq E]

/-- Exact repaired-Wilken `argD`, `argE = 0`, `zetaDeg = 0`, `muBase 1`, and `lambdaOp` at every
transfinite post-diagonal landmark `a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` with
`ω ≤ δ < a < smallVeblenOrdinal` (covering both limit and successor `δ`). -/
theorem repaired_post_transfinite_landmark_lambda {δ : O} (hω : ω ≤ δ)
    (hδ : δ < postTransfiniteLandmark δ) (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    let a := postTransfiniteLandmark δ
    argD stdΩ a = postTransfiniteArg δ ∧ argE stdΩ a = 0 ∧ zetaDeg stdΩ a = 0 ∧
      muBase 1 a = postMixedIndex a δ ∧
      lambdaOp stdΩ (baseΩ a) a = a * postMixedExp a δ := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  have AI : a < infOp 1 := eps_first_sector_bho_inf B.le
  have hδΩ : δ < Ω := hδ.trans (hsvo.trans svo_lt_Ω₁)
  have Dom : postTransfiniteArg δ < thetaSup stdΩ 2 1 := postTransfiniteArg_domain hδΩ
  have DLim : postTransfiniteArg δ < thetaLimSup stdΩ 1 :=
    Dom.trans_le (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 2) 1) 0)
  have Θ : thetaLim stdΩ 0 (postTransfiniteArg δ) = a := postTransfiniteArg_theta hδ hsvo
  have Div : Ω ∣ postTransfiniteArg δ := dvd_mul_right Ω _
  have AD : argD stdΩ a = postTransfiniteArg δ := by
    rw [← Θ]
    simpa only [add_zero] using (theta0_argD stdLadder (s := 0) (d := postTransfiniteArg δ)
      (by simpa only [add_zero] using DLim) Div Ω₁_pos)
  have AE : argE stdΩ a = 0 := by
    rw [← Θ, argE, arg0_thetaLim stdLadder DLim, Ordinal.mod_eq_zero_of_dvd Div]
  have Z : zetaDeg stdΩ a = 0 := by simp [zetaDeg, AE, logend]
  have N : argD stdΩ a ≠ 0 := by
    rw [AD, postTransfiniteArg]
    have hpos : (0 : O) < Ω * ω + Ω + δ := (Ω₁_pos.trans_le le_add_self).trans_le le_self_add
    exact (mul_pos Ω₁_pos hpos).ne'
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have hM0 : muBase 1 a = postMixedIndex a δ :=
    (secOmegaSucc_ge_omega_wilken_mu hω hδ hsvo).trans (postMixedIndex_eq_pow E).symm
  have MU : muOp stdΩ (baseΩ a) a = postMixedIndex a δ := by
    simpa only [muBase, baseΩ_one] using hM0
  have v : (ω : O) ∣ a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) (one_lt_of_eps E).pos.ne' (omega0_le_of_opow_self E)
  have hlim_le : limPart δ ≤ δ := le_self_add.trans (limPart_add_mod δ).le
  have hlim_lt : limPart δ < a := hlim_le.trans_lt hδ
  have hlim_ne : limPart δ ≠ 0 := by
    intro h0
    have h1 := limPart_add_mod δ
    rw [h0, zero_add] at h1
    exact (h1 ▸ Ordinal.mod_lt δ omega0_ne_zero).not_ge hω
  have W : (ω : O) ∣ diagonalExp a + limPart δ :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left v _) v) (dvd_mul_right (ω : O) (δ / ω))
  have C : chi (baseΩ a) (diagonalExp a + limPart δ) = 0 := by
    rw [chi_add (baseLadder (.inr E)) _ hlim_ne]
    exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt δ omega0_ne_zero)
  have hExpSplit : postMixedExp a δ = (diagonalExp a + limPart δ) + (m : O) := by
    rw [postMixedExp, cutExp, ← add_assoc, show a * ω + a = diagonalExp a from rfl,
      add_assoc, ← hm, limPart_add_mod δ]
  have L : lambdaOp stdΩ (baseΩ a) a = a * postMixedExp a δ := by
    rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) T N).2, Z, add_zero, MU,
      rhoOp_eq (k := m) W (by rw [postMixedIndex, mu_log_pow, hExpSplit]), C, Nat.sub_zero,
      baseΩ_zero, hExpSplit]
  exact ⟨AD, AE, Z, hM0, L⟩


/-! ### Section 2: Pre-Landmark Strict `μ` Bound for Transfinite Post-Diagonal Modes -/

/-- Before `postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` (with `ω ≤ δ < postTransfiniteLandmark δ < SVO`),
every epsilon number `b` with `δ < b < postTransfiniteLandmark δ` has strictly smaller repaired-Wilken
height cap `muBase 1 b < postMixedIndex b δ`. -/
theorem repaired_post_transfinite_cap_strictly_smaller_before_landmark {δ b : O}
    (hω : ω ≤ δ) (hδ : δ < postTransfiniteLandmark δ)
    (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal)
    (E : IsEps b) (hδb : δ < b) (B : b < postTransfiniteLandmark δ) :
    muBase 1 b < postMixedIndex b δ := by
  let w := postTransfiniteLandmark δ
  let L := stdLadder
  let M := baseLadder (.inr E)
  have wI : w < infOp 1 := by rw [infOp_one]; exact hsvo.trans svo_lt_oneInf
  have bI : b < infOp 1 := B.trans wI
  have bT : IsTheta0 stdΩ b := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1 : O))
      (epsP₁₉ E) (one_lt_of_eps E).le bI
  obtain ⟨bd, _, bv⟩ := bT.spec L
  have hδΩ : δ < Ω := hδ.trans (hsvo.trans svo_lt_Ω₁)
  have wd : postTransfiniteArg δ < thetaLimSup stdΩ 1 :=
    (postTransfiniteArg_domain hδΩ).trans_le
      (Ordinal.le_iSup (fun k => thetaSup stdΩ (k + 2) 1) 0)
  have DC : UpperClosed stdΩ 0 d := by
    rw [← d_expr]
    exact .theta (by decide)
      ((stdLadder.add_one_lt (stdLadder.lt_succ 1)).trans (Omega_lt_thetaLimSup stdLadder 1))
      (.sum (UpperClosed.omega stdLadder (m := 0) (k := 1) (by decide)) (.small le_rfl))
  have TLow : TLim stdΩ 1 d := TLim_mono L (DC.tlimZero L) 1 (by decide)
  have starLo : starLim stdΩ 0 d ≤ 1 := UpperClosed.star_le L DC TLow
  have Sq : TLim stdΩ 1 (Ω * Ω) := by
    rw [show Ω * Ω = thetaLim stdΩ 1 Ω from (thetaLim_one_Omega1_of_ladder L).symm]
    have T : TLim stdΩ 1 Ω := by
      change TLim stdΩ 1 (stdΩ 1)
      rw [← thetaLim_zero L 1]
      exact .high le_rfl (L.pos 3) (.lowΩ (L.pos 1))
    exact .high le_rfl ((L.lt_succ 1).trans (L.lt_succ 2)) T
  have starSq : starLim stdΩ 0 (Ω * Ω) = 0 := starLim_zero_Omega1_sq_of_ladder L
  have Tail := WilkenBridgeRelativeGammaZero.omega1_mul_tlim_and_starLim
    (.inl rfl : IsE1 (1 : O)) (hδb.trans bI)
  rw [baseΩ_one] at Tail
  have Mid : starLim stdΩ 0 (d + Ω * Ω) ≤ 1 := (starLim_add_le L TLow Sq).trans
    (max_le starLo (starSq.trans_le zero_le))
  have ws : starLim stdΩ 0 (postTransfiniteArg δ) < b := by
    rw [postTransfiniteArg, mul_add, mul_add, ← show d = Ω * (Ω * ω) from rfl]
    exact (starLim_add_le L (.add TLow Sq) Tail.2.1).trans_lt
      (max_lt (Mid.trans_lt (one_lt_of_eps E)) (Tail.2.2.2.2.trans_lt hδb))
  have LT := (thetaLim_lt_thetaLim_iff L bd wd).1
    (bv.trans_lt (B.trans_eq (postTransfiniteArg_theta hδ hsvo).symm))
  have bA : argD stdΩ b < postTransfiniteArg δ :=
    (le_self_add.trans (argD_add_argE b).le).trans_lt
      (LT.resolve_right (fun Q => ws.not_ge (bv.symm.trans_le Q))).1
  have b0 : baseΩ b 0 < oneInf stdΩ := by rw [baseΩ_zero, ← infOp_one]; exact bI
  have lo : stdΩ 0 ≤ baseΩ b 0 := by rw [stdΩ_zero, baseΩ_zero]; exact (one_lt_of_eps E).le
  obtain ⟨_, _, IT0⟩ := IT.total L M b0 lo (argD_mem_TRestr L bT)
  obtain ⟨_, q, _, ITq, QQ, _⟩ := IT.divideOmega L M b0 lo E IT0 (lvl_dvd 0 _)
  rw [baseΩ_zero] at QQ
  have qD : argD stdΩ b / Ω = q := by rw [QQ, Ordinal.mul_div_cancel _ Ω₁_pos.ne']
  let cap := Ω * ω + Ω
  have QU : q < cap + δ := (mul_lt_mul_iff_right₀ Ω₁_pos).1 (by rw [← QQ]; exact bA)
  have dv : (ω : O) ∣ cap := dvd_add (dvd_mul_of_dvd_left omega_dvd_Omega _) omega_dvd_Omega
  obtain ⟨k, K⟩ := IT_Omega_mul_omega_add_Omega E (by rwa [← infOp_one])
  have ITtop := iotaT_eq L M b0 K
  have Lim : IsSuccLimit (diagonalExp b) :=
    isSuccLimit_add (b * ω) (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)
  have hExpEq : postMixedExp b δ = diagonalExp b + δ := by
    rw [postMixedExp, cutExp, ← add_assoc]; rfl
  have Target : iotaT stdΩ (baseΩ b) (limPart q) +
      ↑(chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q))) + q % ω < postMixedExp b δ := by
    rw [hExpEq]
    rcases lt_or_ge q cap with Z | Z
    · obtain ⟨m, G⟩ := exists_lim_nat q
      have Lq := ITq.tsub L M b0
      rw [G] at Lq
      have Hq := restrPrefix L Lq
      have I := (iotaT_lt_iff L M b0 lo Hq (K.tsub L M b0)).2
        ((le_self_add.trans_eq (limPart_add_mod q)).trans_lt Z)
      rw [ITtop] at I
      have fin (x : O) (H : x < diagonalExp b) : ∀ m : ℕ, x + (m : O) < diagonalExp b := by
        intro n
        induction n with
        | zero => simpa only [Nat.cast_zero, add_zero] using H
        | succ n IH => rw [Nat.cast_succ, ← add_assoc]; exact Lim.add_one_lt IH
      have U := fin _ I (chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)))
      obtain ⟨v, V⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q omega0_ne_zero)
      rw [V]
      exact (fin _ U v).trans_le le_self_add
    · obtain ⟨z, R⟩ := exists_add_of_le Z
      have Zlt : z < δ := (add_lt_add_iff_left cap).1 (R.symm.trans_lt QU)
      rcases lt_or_ge z ω with Zw | Zw
      · obtain ⟨m, MD⟩ := Ordinal.lt_omega0.1 Zw
        have J : q = cap + (m : O) := R.trans (congrArg (cap + ·) MD)
        obtain ⟨Lp, Mp⟩ := split_lim_nat m dv
        have C : chi (baseΩ b) (b * ω + b) = 1 := by
          rw [chi_add M _ (one_lt_of_eps E).pos.ne']
          have J := chi_Omega0 (Ω := baseΩ b)
          rw [baseΩ_zero] at J
          exact J
        rw [J, Lp, ITtop, C, Nat.cast_one, Mp, show b * ω + b = diagonalExp b from rfl, add_assoc]
        have h1m : (1 : O) + (m : O) < ω := by
          rw [show (1 : O) + (m : O) = ((1 + m : ℕ) : O) by exact_mod_cast rfl]
          exact natCast_lt_omega0 (1 + m)
        exact (add_lt_add_iff_left _).2 (h1m.trans_le hω)
      · obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt z omega0_ne_zero)
        have hlim_le : limPart z ≤ z := le_self_add.trans (limPart_add_mod z).le
        have hlim_lt : limPart z < b := hlim_le.trans_lt (Zlt.trans hδb)
        have hlim_ne : limPart z ≠ 0 := by
          intro h0
          have h1 := limPart_add_mod z
          rw [h0, zero_add] at h1
          exact (h1 ▸ Ordinal.mod_lt z omega0_ne_zero).not_ge Zw
        have hqEq : q = (cap + limPart z) + (m : O) := by
          calc
            q = cap + z := R
            _ = cap + (limPart z + z % ω) := by rw [limPart_add_mod z]
            _ = (cap + limPart z) + (m : O) := by rw [hm, ← add_assoc]
        have hdv' : (ω : O) ∣ cap + limPart z := dvd_add dv (dvd_mul_right (ω : O) (z / ω))
        obtain ⟨Lp, Mp⟩ := split_lim_nat m hdv'
        have hb_lt_Ω : b < Ω := (B.trans hsvo).trans svo_lt_Ω₁
        have hb_le_cap : b ≤ cap := hb_lt_Ω.le.trans le_add_self
        have hcap_ne : cap ≠ 0 := (Ω₁_pos.trans_le le_add_self).ne'
        have hΩ_princ : IsPrincipal (· + ·) Ω := stdLadder.principal 1
        have hdiv : ∀ p, IsPrincipal (· + ·) p → p ≠ 0 → p ≤ limPart z →
            p ∣ cap ∧ p ∣ b * ω + b := by
          intro p hp hp0 hple
          have hpb : p ≤ b := hple.trans hlim_lt.le
          have hp_dvd_b : p ∣ b :=
            principal_dvd_of_le hp hp0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hpb
          have hp_dvd_Ω : p ∣ Ω :=
            principal_dvd_of_le hp hp0 hΩ_princ Ω₁_pos.ne' (hpb.trans hb_lt_Ω.le)
          exact ⟨dvd_add (dvd_mul_of_dvd_left hp_dvd_Ω _) hp_dvd_Ω,
            dvd_add (dvd_mul_of_dvd_left hp_dvd_b _) hp_dvd_b⟩
        obtain ⟨k', K'⟩ := IT_add_lt_base (a := b) (limPart z) hb_le_cap hcap_ne hdiv ⟨k, K⟩ hlim_lt
        have ITq' : iotaT stdΩ (baseΩ b) (cap + limPart z) = b * ω + b + limPart z :=
          iotaT_eq L M b0 K'
        have C0 : chi (baseΩ b) (b * ω + b + limPart z) = 0 := by
          rw [chi_add M _ hlim_ne]
          exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
        rw [hqEq, Lp, ITq', C0, Nat.cast_zero, add_zero, Mp,
          show b * ω + b = diagonalExp b from rfl, add_assoc, ← hm, limPart_add_mod z]
        exact (add_lt_add_iff_left _).2 Zlt
  rw [muBase, baseΩ_one, muOp, qD, postMixedIndex]
  exact (isNormal_opow one_lt_omega0).strictMono Target

/-- Unconditional specialization of `repaired_post_transfinite_cap_strictly_smaller_before_landmark`
at `δ = ω` (where `ω < b` holds automatically for every epsilon number `b`): every epsilon
`b < postTransfiniteLandmark ω = φ(ω + 1, ω, 0)` satisfies `muBase 1 b < postMixedIndex b ω`. -/
theorem repaired_post_omega_cap_strictly_smaller_before_landmark {b : O}
    (E : IsEps b) (B : b < postTransfiniteLandmark ω) :
    muBase 1 b < postMixedIndex b ω := by
  have hωlt : ω < postTransfiniteLandmark ω :=
    omega0_lt_of_eps (postTransfiniteLandmark_eps ω)
  have hωb : ω < b := omega0_lt_of_eps E
  exact repaired_post_transfinite_cap_strictly_smaller_before_landmark
    le_rfl hωlt (postTransfiniteLandmark_lt_svo omega_lt_svo) E hωb B

/-! ### Section 3: Unconditional Local Tracking Totals on `δ = ω` and `δ = ω + (n + 1)` -/

/-- Unconditional local tracking total on `a * (diagonalExp a + ω) + r` (`r < a`), without any
prior-wall hypothesis: using `omega_grid_pair`, the limit carry `+ 1` appears unconditionally. -/
theorem repaired_post_omega_local_total {a r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a)
    (X : s.x = a * (diagonalExp a + ω) + r) :
    (localCountableFix s).total = a * (diagonalExp a + ω) + 1 + (trackingPair [] r).total := by
  let p : O := a * (a * ω)
  let u : O := a * ω + r
  let q : O := a * a + u
  have ap : 0 < a := (one_lt_of_eps E).pos
  have Ea : (ω : O) ^ a = a := E
  have P : (ω : O) ^ (a + (a + 1)) = p := by rw [opow_add, opow_add_one, Ea]
  have AA : (ω : O) ^ (a + a) = a * a := by rw [opow_add, Ea]
  have AW : (ω : O) ^ (a + 1) = a * ω := by rw [opow_add_one, Ea]
  have uLtAA : u < a * a := by
    have h1 : u < a * (ω + 1) := by
      rw [mul_add_one]; exact (add_lt_add_iff_left _).2 RA
    have h2 : ω + 1 < a :=
      (NativeMuFirstLevel.eps_limit E ap).add_one_lt (omega0_lt_of_eps E)
    exact h1.trans ((isNormal_mul_right ap).strictMono h2)
  have qLtP : q < p := by
    have h1 : q < (a * a) * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 uLtAA
    have h2 : (a * a) * 2 < (a * a) * ω :=
      (isNormal_mul_right (mul_pos ap ap)).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    simpa only [p, mul_assoc] using h1.trans h2
  have XP : s.x = (ω : O) ^ (a + (a + 1)) + q := by
    rw [P, X, diagonalExp, cutExp, mul_add, mul_add]
    simp only [p, q, u, add_assoc]
  have QP : 0 < q := (mul_pos ap ap).trans_le le_self_add
  have uP : 0 < u := (mul_pos ap omega0_pos).trans_le le_self_add
  have U1 : s.x < (ω : O) ^ (a + (a + 1) + 1) := by
    rw [XP, opow_add_one, P]
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have hL : p + p ≤ p * ω := by rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le p
    exact ((add_lt_add_iff_left _).2 qLtP).trans_le hL
  have hU : ∀ w : State primaryBlock, w.stack = .push .unit a → w.x = u →
      (localCountableFix w).total = a * ω + 1 + (trackingPair [] r).total := by
    intro w W Z
    rcases eq_zero_or_pos r with rfl | hrP
    · simp only [u, add_zero] at Z
      rw [omega_grid_pair E AH w W Z, Pair.total, empty_tracking_zero_total, add_zero]
    · have ZP : w.x = (ω : O) ^ (a + 1) + r := by rw [AW, Z]
      have U3 : w.x < (ω : O) ^ (a + 1 + 1) := by
        rw [ZP, opow_add_one (ω : O) (a + 1), AW]
        have hrAW : r < a * ω :=
          RA.trans (by simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0)
        have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
        have hL : a * ω + a * ω ≤ (a * ω) * ω := by
          rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * ω)
        exact ((add_lt_add_iff_left _).2 hrAW).trans_le hL
      have H3 := local_sum_of_head_power w hrP ZP U3
        (fun v V Y => congrArg Pair.total (omega_grid_pair E AH v (V.trans W) (Y.trans AW)))
        (fun v V Y => (congrArg Pair.total
          (erased_tail_evaluates_globally E AH v (V.trans W) (Y.trans_lt RA))).trans
          (congrArg (fun x : O => (trackingPair [] x).total) Y))
      simpa only [Pair.total] using H3
  have hTailQ : ∀ t : State primaryBlock, t.stack = s.stack → t.x = q →
      (localCountableFix t).total = a * a + a * ω + 1 + (trackingPair [] r).total := by
    intro t T Y
    have YP : t.x = (ω : O) ^ (a + a) + u := by rw [AA, Y]
    have U2 : t.x < (ω : O) ^ (a + a + 1) := by
      rw [YP, opow_add_one, AA]
      have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
      have hL : a * a + a * a ≤ (a * a) * ω := by
        rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * a)
      exact ((add_lt_add_iff_left _).2 uLtAA).trans_le hL
    have H2 := local_sum_of_head_power t uP YP U2
      (fun w W Z => relative_diagonal_principal_tracking_total E AH w (W.trans (T.trans S))
        (Z.trans AA))
      (fun w W Z => hU w (W.trans (T.trans S)) Z)
    have hAWP : IsPrincipal (· + ·) (a * ω) := by
      rw [← AW]; exact isPrincipal_add_omega0_opow _
    have hAlt : a < a * ω := by
      simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
    rw [H2]
    simp only [add_assoc, ← add_assoc a (a * ω), hAWP.add_eq_right hAlt]
  have Total := local_sum_of_head_power s QP XP U1
    (fun t T Y => congrArg Pair.total (base_grid_pair E AH t (T.trans S) (Y.trans P)))
    hTailQ
  have AAP : IsPrincipal (· + ·) (a * a) := by
    rw [← AA]; exact isPrincipal_add_omega0_opow _
  have B : a + 1 < a * a := by
    have L : a + 1 < a * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    exact L.trans ((isNormal_mul_right ap).strictMono (h2.trans_le (omega0_le_of_opow_self E)))
  rw [Total, Pair.total]
  change p + (a + 1) + (a * a + a * ω + 1 + (trackingPair [] r).total) = _
  rw [add_assoc p, add_assoc (a * a), add_assoc (a * a), ← add_assoc (a + 1) (a * a),
    AAP.add_eq_right B, diagonalExp, cutExp, mul_add, mul_add]
  simp only [p, add_assoc]

/-- Unconditional local tracking total on `a * (diagonalExp a + (ω + (n + 1))) + r` (`n : ℕ`, `r < a`),
without any prior-wall hypothesis: the `+ 1` limit carry from `a * ω` is absorbed into `a * (n + 1)`
because `1 < a` and `a` is additively principal. -/
theorem repaired_post_omega_succ_local_total {a r : O}
    (E : IsEps a) (AH : a ≤ towerID 1) (n : ℕ) (RA : r < a)
    (s : State primaryBlock) (S : s.stack = .push .unit a)
    (X : s.x = a * (diagonalExp a + (ω + ((n + 1 : ℕ) : O))) + r) :
    (localCountableFix s).total =
      a * (diagonalExp a + (ω + ((n + 1 : ℕ) : O))) + (trackingPair [] r).total := by
  let p : O := a * (a * ω)
  let v : O := a * ((n : O) + 1) + r
  let u : O := a * ω + v
  let q : O := a * a + u
  have ap : 0 < a := (one_lt_of_eps E).pos
  have Ea : (ω : O) ^ a = a := E
  have P : (ω : O) ^ (a + (a + 1)) = p := by rw [opow_add, opow_add_one, Ea]
  have AA : (ω : O) ^ (a + a) = a * a := by rw [opow_add, Ea]
  have AW : (ω : O) ^ (a + 1) = a * ω := by rw [opow_add_one, Ea]
  have vLtAW : v < a * ω := by
    have h1 : v < a * (((n : O) + 1) + 1) := by
      rw [mul_add_one]; exact (add_lt_add_iff_left _).2 RA
    have h2 : (((n : O) + 1) + 1) < ω := by
      have hcast : (((n : O) + 1) + 1) = (((n + 2 : ℕ) : O)) := by exact_mod_cast rfl
      rw [hcast]; exact natCast_lt_omega0 (n + 2)
    exact h1.trans ((isNormal_mul_right ap).strictMono h2)
  have uLtAA : u < a * a := by
    have h1 : u < (a * ω) * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 vLtAW
    have h2 : (a * ω) * 2 < a * a := by
      rw [mul_assoc]
      have hω2 : ω * 2 < a := by
        rw [Ordinal.mul_two]
        exact (principal_of_eps E) (omega0_lt_of_eps E) (omega0_lt_of_eps E)
      exact (isNormal_mul_right ap).strictMono hω2
    exact h1.trans h2
  have qLtP : q < p := by
    have h1 : q < (a * a) * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 uLtAA
    have h2 : (a * a) * 2 < (a * a) * ω :=
      (isNormal_mul_right (mul_pos ap ap)).strictMono
        (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    simpa only [p, mul_assoc] using h1.trans h2
  have XP : s.x = (ω : O) ^ (a + (a + 1)) + q := by
    rw [P, X, diagonalExp, cutExp, Nat.cast_succ, mul_add, mul_add, mul_add]
    simp only [p, q, u, v, add_assoc]
  have QP : 0 < q := (mul_pos ap ap).trans_le le_self_add
  have uP : 0 < u := (mul_pos ap omega0_pos).trans_le le_self_add
  have vP : 0 < v := (mul_pos ap (lt_add_one (n : O)).bot_lt).trans_le le_self_add
  have U1 : s.x < (ω : O) ^ (a + (a + 1) + 1) := by
    rw [XP, opow_add_one, P]
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    have hL : p + p ≤ p * ω := by rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le p
    exact ((add_lt_add_iff_left _).2 qLtP).trans_le hL
  have hU : ∀ w : State primaryBlock, w.stack = .push .unit a → w.x = u →
      (localCountableFix w).total = a * ω + a * ((n : O) + 1) + (trackingPair [] r).total := by
    intro w W Z
    have ZP : w.x = (ω : O) ^ (a + 1) + v := by rw [AW, Z]
    have U3 : w.x < (ω : O) ^ (a + 1 + 1) := by
      rw [ZP, opow_add_one (ω : O) (a + 1), AW]
      have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
      have hL : a * ω + a * ω ≤ (a * ω) * ω := by
        rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * ω)
      exact ((add_lt_add_iff_left _).2 vLtAW).trans_le hL
    have H3 := local_sum_of_head_power w vP ZP U3
      (fun z V Y => congrArg Pair.total (omega_grid_pair E AH z (V.trans W) (Y.trans AW)))
      (fun z V Y => repaired_singleton_mul_nat_add_tail_total E AH n RA z (V.trans W) Y)
    have h1n : (1 : O) + (n : O) = (n : O) + 1 := by exact_mod_cast Nat.add_comm 1 n
    have hAbs1 : (1 : O) + a * ((n : O) + 1) = a * ((n : O) + 1) := by
      rw [← h1n, mul_add, mul_one, ← add_assoc, (principal_of_eps E).add_eq_right (one_lt_of_eps E)]
    change (localCountableFix w).total =
      a * ω + 1 + (a * ((n : O) + 1) + (trackingPair [] r).total) at H3
    rw [H3, add_assoc (a * ω), ← add_assoc (1 : O), hAbs1, ← add_assoc]
  have hTailQ : ∀ t : State primaryBlock, t.stack = s.stack → t.x = q →
      (localCountableFix t).total =
        a * a + a * ω + a * ((n : O) + 1) + (trackingPair [] r).total := by
    intro t T Y
    have YP : t.x = (ω : O) ^ (a + a) + u := by rw [AA, Y]
    have U2 : t.x < (ω : O) ^ (a + a + 1) := by
      rw [YP, opow_add_one, AA]
      have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
      have hL : a * a + a * a ≤ (a * a) * ω := by
        rw [← Ordinal.mul_two]; exact mul_le_mul_right h2.le (a * a)
      exact ((add_lt_add_iff_left _).2 uLtAA).trans_le hL
    have H2 := local_sum_of_head_power t uP YP U2
      (fun w W Z => relative_diagonal_principal_tracking_total E AH w (W.trans (T.trans S))
        (Z.trans AA))
      (fun w W Z => hU w (W.trans (T.trans S)) Z)
    have hAWP : IsPrincipal (· + ·) (a * ω) := by
      rw [← AW]; exact isPrincipal_add_omega0_opow _
    have hAlt : a < a * ω := by
      simpa only [mul_one] using (isNormal_mul_right ap).strictMono one_lt_omega0
    rw [H2]
    simp only [add_assoc, ← add_assoc a (a * ω), hAWP.add_eq_right hAlt]
  have Total := local_sum_of_head_power s QP XP U1
    (fun t T Y => congrArg Pair.total (base_grid_pair E AH t (T.trans S) (Y.trans P)))
    hTailQ
  have AAP : IsPrincipal (· + ·) (a * a) := by
    rw [← AA]; exact isPrincipal_add_omega0_opow _
  have B : a + 1 < a * a := by
    have L : a + 1 < a * 2 := by
      rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have h2 : (2 : O) < ω := by simpa only [Nat.cast_two] using natCast_lt_omega0 2
    exact L.trans ((isNormal_mul_right ap).strictMono (h2.trans_le (omega0_le_of_opow_self E)))
  rw [Total, Pair.total]
  change p + (a + 1) + (a * a + a * ω + a * ((n : O) + 1) + (trackingPair [] r).total) = _
  rw [add_assoc p, add_assoc (a * a), add_assoc (a * a), ← add_assoc (a + 1) (a * a),
    AAP.add_eq_right B]
  simp only [p, diagonalExp, cutExp, Nat.cast_succ, mul_add, add_assoc]


/-! ### Section 4: Global Walls, Native/Repaired Bridges, and First-Host Dichotomy at `φ(ω + 1, ω, 0)` -/

/-- Exact repaired-Wilken global wall at every transfinite post-diagonal landmark
`a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` (`ω ≤ δ < a < smallVeblenOrdinal`),
conditional on the prior-wall hypothesis `∀ β < a, (trackingPair [] β).total < a`. -/
theorem repaired_post_transfinite_landmark_global_wall {δ : O} (hω : ω ≤ δ)
    (hδ : δ < postTransfiniteLandmark δ) (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal)
    (Prior : ∀ β < postTransfiniteLandmark δ, (trackingPair [] β).total < postTransfiniteLandmark δ) :
    let a := postTransfiniteLandmark δ
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a δ + (trackingPair [] (logend δ)).total := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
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
  have hExpEq : postMixedExp a δ = diagonalExp a + δ := by
    rw [postMixedExp, cutExp, ← add_assoc]; rfl
  have hLam : s.x = a * (diagonalExp a + δ) + 0 := by
    rw [add_zero, ← hExpEq]
    exact (repaired_post_transfinite_landmark_lambda hω hδ hsvo).2.2.2.2
  have Loc : (localCountableFix s).total =
      a * postMixedExp a δ + (trackingPair [] (logend δ)).total := by
    have h := repaired_post_transfinite_grid_total E B.le hω hδ (one_lt_of_eps E).pos Prior s rfl hLam
    rwa [empty_tracking_zero_total, add_zero, ← hExpEq] at h
  have MU : muBase 1 a = postMixedIndex a δ :=
    (repaired_post_transfinite_landmark_lambda hω hδ hsvo).2.2.2.1
  have Lo : 1 < muBase 1 a := by
    rw [MU, postMixedIndex]
    have hpos : (0 : O) < postMixedExp a δ :=
      (omega0_pos.trans_le hω).trans_le (hExpEq ▸ le_add_self)
    exact one_lt_opow.2 ⟨one_lt_omega0, hpos.ne'⟩
  have U : muBase 1 a < nextEps a :=
    HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E B
  have P : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
    repaired_principal_nu_next_epsilon E B.le (muBase_principal 1 a) Lo le_rfl U.le T
      (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a + a * muBase 1 a = a * muBase 1 a := by
    rw [← show a * (1 + muBase 1 a) = a + a * muBase 1 a by rw [mul_add, mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  rw [global_epsilon_wall_formula E I Lo, first_sector_epsilon_grid_identity E B.le, P,
    ← add_assoc, AB, show lambdaOp stdΩ (baseΩ a) a = l from rfl, F, Loc, ← add_assoc]

/-- **Unconditional** exact repaired-Wilken global wall at the first transfinite post-diagonal
landmark `postTransfiniteLandmark ω = φ(ω + 1, ω, 0)`:
`(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a ω + 1`. -/
theorem repaired_post_omega_global_wall :
    let a := postTransfiniteLandmark ω
    (trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a ω + 1 := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps ω
  have hωlt : ω < a := omega0_lt_of_eps E
  have hsvo : a < smallVeblenOrdinal := postTransfiniteLandmark_lt_svo omega_lt_svo
  have B : a < towerID 1 := postTransfiniteLandmark_lt_towerID_one omega_lt_svo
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
  have hExpEq : postMixedExp a ω = diagonalExp a + ω := by
    rw [postMixedExp, cutExp, ← add_assoc]; rfl
  have hLam : s.x = a * (diagonalExp a + ω) + 0 := by
    rw [add_zero, ← hExpEq]
    exact (repaired_post_transfinite_landmark_lambda le_rfl hωlt hsvo).2.2.2.2
  have Loc : (localCountableFix s).total = a * postMixedExp a ω + 1 := by
    have h := repaired_post_omega_local_total E B.le (one_lt_of_eps E).pos s rfl hLam
    rwa [empty_tracking_zero_total, add_zero, ← hExpEq] at h
  have MU : muBase 1 a = postMixedIndex a ω :=
    (repaired_post_transfinite_landmark_lambda le_rfl hωlt hsvo).2.2.2.1
  have Lo : 1 < muBase 1 a := by
    rw [MU, postMixedIndex]
    have hpos : (0 : O) < postMixedExp a ω := omega0_pos.trans_le (hExpEq ▸ le_add_self)
    exact one_lt_opow.2 ⟨one_lt_omega0, hpos.ne'⟩
  have U : muBase 1 a < nextEps a :=
    HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E B
  have P : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
    repaired_principal_nu_next_epsilon E B.le (muBase_principal 1 a) Lo le_rfl U.le T
      (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have AB : a + a * muBase 1 a = a * muBase 1 a := by
    rw [← show a * (1 + muBase 1 a) = a + a * muBase 1 a by rw [mul_add, mul_one],
      (muBase_principal 1 a).1.add_eq_right Lo]
  rw [global_epsilon_wall_formula E I Lo, first_sector_epsilon_grid_identity E B.le, P,
    ← add_assoc, AB, show lambdaOp stdΩ (baseΩ a) a = l from rfl, F, Loc, ← add_assoc]

/-- **Unconditional** exact repaired-Wilken global wall at every post-`ω` finite successor landmark
`postTransfiniteLandmark (ω + (n + 1)) = φ(ω + 1, ω + (n + 1), 0)` (`n : ℕ`):
`(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a (ω + (n + 1))`. -/
theorem repaired_post_omega_succ_global_wall (n : ℕ) :
    let δ : O := ω + ((n + 1 : ℕ) : O)
    let a := postTransfiniteLandmark δ
    (trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * postMixedExp a δ := by
  intro δ a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have hωle : ω ≤ δ := le_self_add
  have hδlt : δ < a :=
    (principal_of_eps E) (omega0_lt_of_eps E)
      ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps E))
  have hδsvo : δ < smallVeblenOrdinal := by
    have hE0 : IsEps (postLandmark 0) := secOmegaSucc_eps 0
    have hlt0 : δ < postLandmark 0 :=
      (principal_of_eps hE0) (omega0_lt_of_eps hE0)
        ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps hE0))
    have h0svo : (0 : O) < smallVeblenOrdinal :=
      (by simpa only [Nat.cast_zero] using natCast_lt_omega0 0 : (0 : O) < ω).trans omega_lt_svo
    exact hlt0.trans (secOmegaSucc_lt_svo h0svo)
  have hsvo : a < smallVeblenOrdinal := postTransfiniteLandmark_lt_svo hδsvo
  have B : a < towerID 1 := postTransfiniteLandmark_lt_towerID_one hδsvo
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
  have hExpEq : postMixedExp a δ = diagonalExp a + δ := by
    rw [postMixedExp, cutExp, ← add_assoc]; rfl
  have hLam : s.x = a * (diagonalExp a + δ) + 0 := by
    rw [add_zero, ← hExpEq]
    exact (repaired_post_transfinite_landmark_lambda hωle hδlt hsvo).2.2.2.2
  have Loc : (localCountableFix s).total = a * postMixedExp a δ := by
    have h := repaired_post_omega_succ_local_total E B.le n (one_lt_of_eps E).pos s rfl hLam
    rwa [empty_tracking_zero_total, add_zero, ← hExpEq] at h
  have MU : muBase 1 a = postMixedIndex a δ :=
    (repaired_post_transfinite_landmark_lambda hωle hδlt hsvo).2.2.2.1
  have Lo : 1 < muBase 1 a := by
    rw [MU, postMixedIndex]
    have hpos : (0 : O) < postMixedExp a δ :=
      (omega0_pos.trans_le hωle).trans_le (hExpEq ▸ le_add_self)
    exact one_lt_opow.2 ⟨one_lt_omega0, hpos.ne'⟩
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

/-- Unconditional native/repaired-Wilken bridge at every transfinite post-diagonal landmark
`a = postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` (`ω ≤ δ < a < smallVeblenOrdinal`). -/
theorem post_transfinite_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ : O} (hω : ω ≤ δ) (hδ : δ < postTransfiniteLandmark δ)
    (hsvo : postTransfiniteLandmark δ < smallVeblenOrdinal) :
    let a := postTransfiniteLandmark δ
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postMixedIndex a δ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have B : a < towerID 1 := by
    rw [towerID_eq_thetaSup]
    exact hsvo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  obtain ⟨hK, hKW, hMuLe, hMuLt, hNu, _, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR B E
  have hMU : muBase 1 a = postMixedIndex a δ :=
    (repaired_post_transfinite_landmark_lambda hω hδ hsvo).2.2.2.1
  exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hDivIff, hAddIff, hStrictIff, hStrictLt⟩

/-- **Unconditional** native/repaired-Wilken bridge at the first transfinite post-diagonal
landmark `a = postTransfiniteLandmark ω = φ(ω + 1, ω, 0)`, including the exact `+ 1` repaired
wall formula and the unconditional lower bound `(trackingPair [] a).total ≤ lhVal a`. -/
theorem post_omega_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R) :
    let a := postTransfiniteLandmark ω
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postMixedIndex a ω ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (trackingPair [] a).total = nuVal R a (postMixedIndex a ω) + a * postMixedExp a ω + 1 ∧
    (trackingPair [] a).total % a = 1 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro a
  have E : IsEps a := postTransfiniteLandmark_eps ω
  have hωlt : ω < a := omega0_lt_of_eps E
  have hsvo : a < smallVeblenOrdinal := postTransfiniteLandmark_lt_svo omega_lt_svo
  have B : a < towerID 1 := postTransfiniteLandmark_lt_towerID_one omega_lt_svo
  obtain ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    post_transfinite_native_repaired_bridge hR le_rfl hωlt hsvo
  have hWall : (trackingPair [] a).total =
      nuVal R a (postMixedIndex a ω) + a * postMixedExp a ω + 1 := by
    rw [repaired_post_omega_global_wall, ← hNu (muBase 1 a) le_rfl, hMU]
  have hMod : (trackingPair [] a).total % a = 1 := by
    have I : a < infOp 1 := eps_first_sector_bho_inf B.le
    have Lo : 1 < muBase 1 a := by
      rw [hMU, postMixedIndex]
      have hpos : (0 : O) < postMixedExp a ω :=
        omega0_pos.trans_le (by rw [postMixedExp, cutExp, ← add_assoc]; exact le_add_self)
      exact one_lt_opow.2 ⟨one_lt_omega0, hpos.ne'⟩
    have U : muBase 1 a < nextEps a :=
      HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E B
    have P : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
      repaired_principal_nu_next_epsilon E B.le (muBase_principal 1 a) Lo le_rfl U.le
        (singletonScope a E I) (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
    rw [repaired_post_omega_global_wall, P, ← mul_add, Ordinal.mul_add_mod_self,
      Ordinal.mod_eq_of_lt (one_lt_of_eps E)]
  have hWallLe : (trackingPair [] a).total ≤ lhVal a := by
    rcases hMuLe.lt_or_eq with hLt | hEq
    · exact le_self_add.trans (hStrictIff.1 hLt)
    · have AA : a < DotAnswerCoreWall.A :=
        (HeightChainUpper.host.symm ▸ B).trans (nativeChainIndex_lt_A 1)
      obtain ⟨a1, ai⟩ := DotAnswerCoreWall.admissible_epsilon E
      have L0 : IsSuccLimit (postMixedExp a ω) :=
        isSuccLimit_add (a * ω) (isSuccLimit_add a isSuccLimit_omega0)
      have hQ : (ω : O) ^ postMixedExp a ω = muVal R a := hMU.symm.trans hEq
      obtain ⟨w, W0, Lo, _⟩ := terminal_limit_root_wall hR AA E L0 hQ
      obtain ⟨β, hβ, _, _, _, G, _⟩ := raw_post_transfinite_limit_grid E hωlt isSuccLimit_omega0
      have hβ1 : β = 1 := by
        rw [hβ]
        have hlog : logend ω = 1 := by
          apply (isNormal_opow one_lt_omega0).strictMono.injective
          change (ω : O) ^ (logend ω) = (ω : O) ^ (1 : O)
          rw [opow_one]
          exact opow_logend_of_principal isPrincipal_add_omega0 omega0_pos.ne'
        exact hlog
      change w = DotWilkenBridgeRelativeWallAdd.relativeWallIndex a (cutGrid a (a + ω)) at W0
      rw [W0, G, hβ1] at Lo
      have hLiftLe : liftChart R a (nuVal R a (muVal R a))
          (a * postMixedExp a ω + 1) ≤ lhVal a := by
        apply (chart_adjunction hR AA E
          (nuVal_mem_nuSet hR a1 AA ai (le_refl (muVal R a))).1.2).2
        change a * postMixedExp a ω + 1 ≤
          lowerChart R a (nuVal R a ((ω : O) ^ postMixedExp a ω)) (lhVal a) at Lo
        rwa [hQ] at Lo
      have hLiftEq : liftChart R a (nuVal R a (muVal R a))
          (a * postMixedExp a ω + 1) =
          nuVal R a (muVal R a) + a * postMixedExp a ω + 1 := by
        rw [lift_mul_add a1, kappaVal_one hR, hK, hKW]
      rw [hWall, ← hMU, hEq]
      exact hLiftEq ▸ hLiftLe
  exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hWall, hMod, hWallLe,
    hDivIff, hAddIff, hStrictIff, hStrictLt⟩

/-- **Unconditional** native/repaired-Wilken bridge at every post-`ω` finite successor landmark
`a = postTransfiniteLandmark (ω + (n + 1)) = φ(ω + 1, ω + (n + 1), 0)` (`n : ℕ`), including
divisibility of `(trackingPair [] a).total` by `a` and the unconditional lower bound
`(trackingPair [] a).total ≤ lhVal a`. -/
theorem post_omega_succ_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) :
    let δ : O := ω + ((n + 1 : ℕ) : O)
    let a := postTransfiniteLandmark δ
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = postMixedIndex a δ ∧
    muBase 1 a ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
    (trackingPair [] a).total = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ ∧
    (trackingPair [] a).total % a = 0 ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) ∧
    (muBase 1 a < muVal R a → (trackingPair [] a).total < lhVal a) := by
  intro δ a
  have E : IsEps a := postTransfiniteLandmark_eps δ
  have hωle : ω ≤ δ := le_self_add
  have hδlt : δ < a :=
    (principal_of_eps E) (omega0_lt_of_eps E)
      ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps E))
  have hδsvo : δ < smallVeblenOrdinal := by
    have hE0 : IsEps (postLandmark 0) := secOmegaSucc_eps 0
    have hlt0 : δ < postLandmark 0 :=
      (principal_of_eps hE0) (omega0_lt_of_eps hE0)
        ((natCast_lt_omega0 (n + 1)).trans (omega0_lt_of_eps hE0))
    have h0svo : (0 : O) < smallVeblenOrdinal :=
      (by simpa only [Nat.cast_zero] using natCast_lt_omega0 0 : (0 : O) < ω).trans omega_lt_svo
    exact hlt0.trans (secOmegaSucc_lt_svo h0svo)
  have hsvo : a < smallVeblenOrdinal := postTransfiniteLandmark_lt_svo hδsvo
  have B : a < towerID 1 := postTransfiniteLandmark_lt_towerID_one hδsvo
  obtain ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hDivIff, hAddIff, hStrictIff, hStrictLt⟩ :=
    post_transfinite_native_repaired_bridge hR hωle hδlt hsvo
  have hZeta : zetaDeg stdΩ a = 0 :=
    (repaired_post_transfinite_landmark_lambda hωle hδlt hsvo).2.2.1
  have hNotLim : ¬ IsSuccLimit (logend (muBase 1 a)) := by
    have hlog : logend (muBase 1 a) = postMixedExp a δ := by
      rw [hMU, postMixedIndex]
      apply (isNormal_opow one_lt_omega0).strictMono.injective
      exact opow_logend_of_principal (isPrincipal_add_omega0_opow _) (opow_ne_zero _ omega0_pos.ne')
    rw [hlog, postMixedExp, cutExp]
    dsimp only [δ]
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← add_assoc]
    exact Order.not_isSuccLimit_succ _
  obtain ⟨hMod, hWallLe⟩ := all_eps_below_BHO_succ_zero_zeta_wall_le hR B E hZeta hNotLim
  have hWall : (trackingPair [] a).total = nuVal R a (postMixedIndex a δ) + a * postMixedExp a δ := by
    rw [repaired_post_omega_succ_global_wall n, ← hNu (muBase 1 a) le_rfl, hMU]
  exact ⟨hK, hKW, hMU, hMuLe, hMuLt, hNu, hWall, hMod, hWallLe,
    hDivIff, hAddIff, hStrictIff, hStrictLt⟩

/-- **Unconditional First-Host Dichotomy for the First Transfinite Post-Diagonal Mode `δ = ω`:**
there exists a least epsilon `a ≤ nativeChainIndex 1` with `postMixedIndex a ω ≤ muVal R a`;
it satisfies `secOmegaSuccZero < a ≤ postTransfiniteLandmark ω`, `∀ n, postLandmark n < postTransfiniteLandmark ω`,
and:
- if `a < postTransfiniteLandmark ω`, native `mu` strictly exceeds `muBase 1 a` and `lhVal a`
  exceeds `(trackingPair [] a).total` by at least a full `a`-cell;
- if `a = postTransfiniteLandmark ω`, `kappa` and `nu` up to `muBase 1 a` agree and
  `(trackingPair [] a).total ≤ lhVal a`; moreover, if `muVal R a = postMixedIndex a ω`, then
  `muVal R a = muBase 1 a`, `lhVal a / a = (trackingPair [] a).total / a`, and
  `(trackingPair [] a).total ≤ lhVal a < (trackingPair [] a).total + a`. -/
theorem first_post_omega_native_repaired_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∃ a, IsLeast {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b ω ≤ muVal R b} a ∧
      secOmegaSuccZero < a ∧
      a ≤ postTransfiniteLandmark ω ∧
      (∀ n : ℕ, postLandmark n < postTransfiniteLandmark ω) ∧
      (a < postTransfiniteLandmark ω →
        muBase 1 a < muVal R a ∧
        (trackingPair [] a).total + a ≤ lhVal a ∧
        (trackingPair [] a).total < lhVal a) ∧
      (a = postTransfiniteLandmark ω →
        kappaVal R a = fixedOps.kappa [] a ∧
        (∀ j ≤ muBase 1 a, nuVal R a j = fixedOps.nu [a] j) ∧
        (trackingPair [] a).total ≤ lhVal a ∧
        (muVal R a = postMixedIndex a ω →
          muVal R a = muBase 1 a ∧
          lhVal a / a = (trackingPair [] a).total / a ∧
          lhVal a < (trackingPair [] a).total + a)) := by
  let S : Set O := {b : O | b ≤ nativeChainIndex 1 ∧ IsEps b ∧ postMixedIndex b ω ≤ muVal R b}
  let w : O := postTransfiniteLandmark ω
  have hEw : IsEps w := postTransfiniteLandmark_eps ω
  have hB : w < towerID 1 := postTransfiniteLandmark_lt_towerID_one omega_lt_svo
  have hNH : w < nativeChainIndex 1 := postTransfiniteLandmark_lt_nativeChainIndex_one omega_lt_svo
  obtain ⟨hKw, _, hMUw, hMuLew, _, hNuw, _, _, hWallLew, hDivIffw, hAddIffw, _, _⟩ :=
    post_omega_native_repaired_bridge hR
  have hwMem : w ∈ S := ⟨hNH.le, hEw, hMUw.symm.trans_le hMuLew⟩
  have hS : S.Nonempty := ⟨w, hwMem⟩
  let a : O := sInf S
  have haMem : a ∈ S := csInf_mem hS
  have hL : IsLeast S a := ⟨haMem, fun b hb => csInf_le (OrderBot.bddBelow S) hb⟩
  have hLe : a ≤ w := hL.2 hwMem
  have hGtDiag : secOmegaSuccZero < a := by
    have hP1 : postPower a 1 ≤ postMixedIndex a ω := by
      rw [postPower, postMixedIndex]
      apply (isNormal_opow one_lt_omega0).monotone
      rw [postExp, postMixedExp, cutExp, ← add_assoc, show a * ω + a = diagonalExp a from rfl,
        add_assoc]
      exact (add_le_add_iff_left _).2
        (by rw [Nat.cast_one, show (1 : O) + 1 = ((2 : ℕ) : O) by exact_mod_cast rfl]
            exact (natCast_lt_omega0 2).le)
    exact positive_post_mode_cannot_occur_at_or_before_diagonal hR (by decide : 0 < 1)
      haMem.1 haMem.2.1 (hP1.trans haMem.2.2)
  have hFinLt : ∀ n : ℕ, postLandmark n < w := by
    intro n
    by_contra hGe
    push Not at hGe
    rcases hGe.lt_or_eq with hLt | hEq
    · have hMuLt := repaired_post_cap_strictly_smaller_before_landmark hEw hLt
      have hPowLt : postPower w n < postMixedIndex w ω := by
        rw [postPower, postMixedIndex]
        apply (isNormal_opow one_lt_omega0).strictMono
        rw [postExp, postMixedExp, cutExp, ← add_assoc, show w * ω + w = diagonalExp w from rfl,
          add_assoc]
        exact (add_lt_add_iff_left _).2
          (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (n + 1))
      exact (hMuLt.trans hPowLt).ne hMUw
    · have hMuFin : muBase 1 w = postPower w n := by
        rw [hEq]
        exact (WilkenBridgeSecondTowerMuExact.secOmegaSucc_finite_wilken_mu n).trans
          (post_power_equation (secOmegaSucc_eps (n : O)) n).symm
      have hPowLt : postPower w n < postMixedIndex w ω := by
        rw [postPower, postMixedIndex]
        apply (isNormal_opow one_lt_omega0).strictMono
        rw [postExp, postMixedExp, cutExp, ← add_assoc, show w * ω + w = diagonalExp w from rfl,
          add_assoc]
        exact (add_lt_add_iff_left _).2
          (by rw [← Nat.cast_succ]; exact natCast_lt_omega0 (n + 1))
      exact hPowLt.ne (hMuFin.symm.trans hMUw)
  have hLtBHO : a < towerID 1 := hLe.trans_lt hB
  obtain ⟨_, _, _, _, _, _, _, _, hStrictIff, hStrictLt⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR hLtBHO haMem.2.1
  refine ⟨a, hL, hGtDiag, hLe, hFinLt, ?_, ?_⟩
  · intro hLt
    have hMuGt : muBase 1 a < muVal R a :=
      (repaired_post_omega_cap_strictly_smaller_before_landmark haMem.2.1 hLt).trans_le haMem.2.2
    exact ⟨hMuGt, hStrictIff.1 hMuGt, hStrictLt hMuGt⟩
  · intro hEq
    rw [hEq]
    refine ⟨hKw, hNuw, hWallLew, ?_⟩
    intro hMuEq
    have hEqBase : muVal R w = muBase 1 w := hMuEq.trans hMUw.symm
    exact ⟨hEqBase, hDivIffw.1 hEqBase, hAddIffw.1 hEqBase⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nOmegaMul2 : ONote := ONote.oadd nOne 2 ONote.zero
private def nOmegaMul2Plus1 : ONote := ONote.oadd nOne 2 nOne
private def nOmegaMul2Plus2 : ONote := ONote.oadd nOne 2 nTwo
private def nPowOmegaMul2 : ONote := ONote.oadd nOmegaMul2 1 ONote.zero
private def nPowOmegaMul2End : ONote := ONote.oadd nOmegaMul2 1 nOmegaMul2Plus1
private def nPowOmegaMul2Plus1 : ONote := ONote.oadd nOmegaMul2Plus1 1 ONote.zero
private def nPowOmegaMul2Plus1End : ONote := ONote.oadd nOmegaMul2Plus1 1 nOmegaMul2Plus2
private def nPowOmegaMul2Plus2 : ONote := ONote.oadd nOmegaMul2Plus2 1 ONote.zero
private def nPowOmegaMul2Plus2End : ONote :=
  ONote.oadd nOmegaMul2Plus2 1 (ONote.oadd nOne 2 (ONote.oadd ONote.zero 3 ONote.zero))

/-- `< ε₀` kernel check (limit exponent `ω * 2` analogy):
`endpoint (ω ^ (ω * 2)) = ω ^ (ω * 2) + ω * 2 + 1`. -/
theorem r1_post_omega_limit_analogy :
    endpoint nPowOmegaMul2 = nPowOmegaMul2End ∧
      intervalCheck ⟨nPowOmegaMul2, by decide⟩ ⟨nPowOmegaMul2End, by decide⟩ = true := by decide

/-- `< ε₀` kernel check (successor after `ω * 2`):
`endpoint (ω ^ (ω * 2 + 1)) = ω ^ (ω * 2 + 1) + ω * 2 + 2`. -/
theorem r1_post_omega_succ1_analogy :
    endpoint nPowOmegaMul2Plus1 = nPowOmegaMul2Plus1End ∧
      intervalCheck ⟨nPowOmegaMul2Plus1, by decide⟩ ⟨nPowOmegaMul2Plus1End, by decide⟩ = true := by
  decide

/-- `< ε₀` kernel check (second successor after `ω * 2`):
`endpoint (ω ^ (ω * 2 + 2)) = ω ^ (ω * 2 + 2) + ω * 2 + 3`. -/
theorem r1_post_omega_succ2_analogy :
    endpoint nPowOmegaMul2Plus2 = nPowOmegaMul2Plus2End ∧
      intervalCheck ⟨nPowOmegaMul2Plus2, by decide⟩ ⟨nPowOmegaMul2Plus2End, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.postTransfiniteLandmark_eps
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.postTransfiniteLandmark_lt_towerID_one
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.postTransfiniteLandmark_lt_nativeChainIndex_one
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_landmark_lambda
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_cap_strictly_smaller_before_landmark
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_omega_cap_strictly_smaller_before_landmark
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_omega_local_total
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_omega_succ_local_total
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_transfinite_landmark_global_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_omega_global_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.repaired_post_omega_succ_global_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.post_transfinite_native_repaired_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.post_omega_native_repaired_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.post_omega_succ_native_repaired_bridge
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.first_post_omega_native_repaired_dichotomy
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.r1_post_omega_limit_analogy
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.r1_post_omega_succ1_analogy
#print axioms LogicUnity.CrossRepo.WilkenBridgePostDiagonalTransfiniteWalls.r1_post_omega_succ2_analogy
