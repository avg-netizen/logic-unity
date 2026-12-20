import LogicUnity.CrossRepo.WilkenLocationAgreement
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowBHOWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import R1Calculator

/-!
# WILKEN-BRIDGE: Exact Repaired-Wilken `μ`, `λ`, Global Wall & Native Grid-Alignment Bridge
on All Higher Ternary Veblen Planes `φ(ω + (n + 1), δ, i)` and Unconditional 2D Weak-Cycle
Agreement Below `second`

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) in two directly complementary directions:

1. **Full Higher Ternary Veblen Planes `a = plane (n + 1) δ i = φ(ω + (n + 1), δ, i)` (`n : ℕ`,
   `δ < a`, `i < a`, `a < towerID 1` — extending `WilkenLocationVertex`/`WilkenLocationValue`
   from the single vertex `(δ, i) = (0, 0)` to the entire 2D plane above `second = φ(ω + 2, 0, 0)`):**
   - `plane_muBase`: exact `muBase 1 a = planeMode a n δ = ω ^ (edge a (n + 1) + modeExp δ)`
     for both finite `δ = m : ℕ` (`chi = 1` carry) and transfinite `ω ≤ δ < a` (`chi = 0`).
   - `plane_lambda`: exact `lambdaOp stdΩ (baseΩ a) a = a * (edge a (n + 1) + δ) + logend i`.
   - `plane_wall` and `plane_wall_mod`: exact repaired-Wilken global wall
     `(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * (edge a (n + 1) + modeExp δ)
       + (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total`
     with exact `% a` remainder `(trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total`.
   - `plane_native_repaired_bridge`: unconditional `κ`, `μ`-lower, common-domain `ν`, and `a`-grid
     wall-alignment dichotomy across every plane point `a < towerID 1`.
   - `plane_finite_zero_logend_wall_le`: unconditional `(trackingPair [] a).total % a = 0` and
     `(trackingPair [] a).total ≤ lhVal a` on every finite-mode zero-`logend i` plane point
     (every `n, m : ℕ`, `i = 0` or `i = j + 1`).

2. **Unconditional 2D Weak-Cycle Agreement Below `second` & Sharpened `through_second` Reduction:**
   - `postBranch_agreement_of_residuals_below_first_band` and
     `postTransfiniteLandmark_agreement_of_logend_below_first_band`: unconditional full `Agreement R`
     at every `postBranch δ i < second` (`i < postBranch δ i`) whose residuals `logend δ, logend i`
     lie below `ε_(φ(2, 0) + ω)`.
   - `through_second_iff_nonweak_limit_eps_ge_band`: sharpens A-R2114 (`through_second_iff_nonweak`)
     and A-R2131 (`through_second_iff_nonweak_limit_eps`) by raising the lower cutoff for remaining
     non-weak limit epsilons from `ε₀` to `ε_(φ(2, 0) + ω)`.

3. **`R1Calculator` `< ε₀` kernel checks (`by decide`).**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open DotWilkenHeight (towerID towerID_eq_thetaSup towerID_lt_W nativeChainIndex)
open RnKappaRecursion (kappaVal lhVal)
open RnCarlsonRow2Recurrence (muVal nuVal)
open HeightStopsTerminalCaps (nextEps)
open HeightThetaSvo hiding O
open FiniteArityVeblen (V V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenBridgeLowKappaLinear (primaryBlock primary_floor)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeFiniteArityVeblenMu (svo_isEps)
open WilkenBridgeSecondTowerMuExact (IT_add_lt_base)
open WilkenBridgeBelowBHOPriorElimination
  (repaired_singleton_grid_and_small_tail_uncond trackingPair_empty_total_lt_eps_of_le_BHO)
open WilkenBridgeAllEpsBelowBHOWalls
  (all_eps_below_BHO_wall_grid_dichotomy all_eps_below_BHO_succ_zero_zeta_wall_le)
open WilkenBridgeFirstBandExactWalls (exactWall_and_kappa_below_eps_phi_two_plus_omega)
open WilkenBridgeNonEpsilonReduction (through_second_iff_nonweak_limit_eps)
open RnQ2DirectUpper (unit)
open WilkenLocation
  (plane plane_V plane_eps plane_data plane_base vertex vertex_eps small_coeff
   edge edge_pow edge_succ edge_one modeExp LocalValue edge_local wall_of_local nat_log
   second second_bound postBranch post_eq_V interior_of_residuals
   Agreement ExactWall)
open WilkenBridgePostDiagonalTransfiniteWalls (postTransfiniteLandmark)
open private dvd_add_of_dvd IT_Omega_mul_omega_add_Omega mod_add_of_omega_dvd
  limPart_add_of_omega_dvd omega_dvd_Omega omega_lt_epsilon omega_lt_svo
  from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open private erased_tail_evaluates_globally empty_tracking_zero_total
  from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd

noncomputable section
set_option maxHeartbeats 3000000

/-! ### Section 1: Exact `muBase 1` on All Higher Ternary Veblen Planes `plane (n + 1) δ i` -/

/-- Unified `μ`-target on the `(n + 1)`-th higher ternary Veblen plane `φ(ω + (n + 1), δ, i)`. -/
def planeMode (a : O) (n : ℕ) (δ : O) : O :=
  (ω : O) ^ (edge a (n + 1) + modeExp δ)

theorem planeMode_finite {a : O} (E : IsEps a) (n m : ℕ) :
    planeMode a n (m : O) = a ^ (ω + ((n + 1 : ℕ) : O)) * (ω : O) ^ ((m + 1 : ℕ) : O) := by
  rw [planeMode, modeExp, if_pos (natCast_lt_omega0 m), opow_add, edge_pow E, Nat.cast_succ]
  rfl

theorem planeMode_infinite {a : O} (E : IsEps a) (n : ℕ) {δ : O} (hω : ω ≤ δ) :
    planeMode a n δ = a ^ (ω + ((n + 1 : ℕ) : O)) * (ω : O) ^ δ := by
  rw [planeMode, modeExp, if_neg hω.not_gt, opow_add, edge_pow E]

theorem plane_lt_svo {n : ℕ} {δ i : O}
    (hδ : δ < smallVeblenOrdinal) (hi : i < smallVeblenOrdinal) :
    plane n δ i < smallVeblenOrdinal := by
  rw [plane_V]
  apply V_lt_svo
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro c (rfl | rfl)
    · exact small_coeff svo_isEps n
    · exact hδ
  · exact hi

theorem plane_lt_towerID_one_of_lt_svo {n : ℕ} {δ i : O}
    (hδ : δ < smallVeblenOrdinal) (hi : i < smallVeblenOrdinal) :
    plane n δ i < towerID 1 := by
  rw [towerID_eq_thetaSup]
  exact (plane_lt_svo hδ hi).trans
    (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

private theorem IT_Omega_edge {a : O} (E : IsEps a) (aI : a < oneInf stdΩ) (n : ℕ) :
    ∃ j, IT stdΩ (baseΩ a) j (Ω * (ω + ((n + 1 : ℕ) : O))) (edge a (n + 1)) := by
  let L := stdLadder
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := aI.trans (oneInf_lt L)
  induction n with
  | zero =>
    have h := IT_Omega_mul_omega_add_Omega E aI
    simpa only [Nat.zero_add, Nat.cast_one, mul_add, mul_one, edge_one,
      DotWilkenBridgeDiagonalCapRaw.diagonalExp, DotWilkenBridgeRankedCapRaw.cutExp] using h
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    have hΩa : IT stdΩ (baseΩ a) 1 Ω a := by
      simpa only [baseΩ_zero] using IT_Omega_shift L M 0
    have hmul_eq : Ω * (ω + ((n + 2 : ℕ) : O)) = Ω * (ω + ((n + 1 : ℕ) : O)) + Ω := by
      rw [Nat.cast_succ, ← add_assoc, mul_add_one]
    have hbase_le : (baseΩ a) 0 ≤ Ω * (ω + ((n + 1 : ℕ) : O)) + Ω := by
      rw [baseΩ_zero]
      exact aΩ.le.trans le_add_self
    have hΩ_dvd_lhs : Ω ∣ Ω * (ω + ((n + 1 : ℕ) : O)) := dvd_mul_right Ω _
    have hlhs_ne : Ω * (ω + ((n + 1 : ℕ) : O)) ≠ 0 :=
      (mul_pos (L.pos 1) (omega0_pos.trans_le le_self_add)).ne'
    have ha_dvd_edge : a ∣ edge a (n + 1) := by
      rw [edge_succ]
      exact dvd_add_of_dvd (by
        have : a ∣ a * ω := dvd_mul_right a ω
        have : a ∣ a * (n : O) := dvd_mul_right a (n : O)
        exact dvd_add_of_dvd (dvd_mul_right a ω) (dvd_mul_right a (n : O))) (dvd_refl a)
    refine ⟨j + 1 + 1, ?_⟩
    rw [hmul_eq, edge_succ (a := a) (n := n + 1)]
    exact IT.add hbase_le (L.principal 1) (L.pos 1).ne' hΩ_dvd_lhs hlhs_ne hj hΩa ha_dvd_edge

private theorem omega_dvd_Omega_edge (n : ℕ) :
    (ω : O) ∣ Ω * (ω + ((n + 1 : ℕ) : O)) :=
  dvd_mul_of_dvd_left omega_dvd_Omega _

private theorem chi_edge_eq_one {a : O} (E : IsEps a) (n : ℕ) :
    chi (baseΩ a) (edge a (n + 1)) = 1 := by
  rw [edge_succ, chi_add (baseLadder (.inr E)) _ (one_lt_of_eps E).pos.ne']
  have J := chi_Omega0 (Ω := baseΩ a)
  rwa [baseΩ_zero] at J

/-- Exact `muBase 1` at every finite-mode point `a = plane (n + 1) m i` (`n, m : ℕ`, `i < a < oneInf stdΩ`). -/
theorem plane_muBase_finite {n m : ℕ} {i : O}
    (B : plane (n + 1) (m : O) i < oneInf stdΩ)
    (I : i < plane (n + 1) (m : O) i) :
    muBase 1 (plane (n + 1) (m : O) i) = planeMode (plane (n + 1) (m : O) i) n (m : O) := by
  let a := plane (n + 1) (m : O) i
  let L := stdLadder
  have E : IsEps a := plane_eps (n + 1) (m : O) i
  let M := baseLadder (.inr E)
  have hm : (m : O) < a := (natCast_lt_omega0 m).trans (omega_lt_epsilon E)
  obtain ⟨hAD, _⟩ := plane_data (n := n + 1) (δ := (m : O)) (i := i) (B.trans (oneInf_lt L)) hm I
  have hdiv : (Ω * (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O))) / Ω =
      Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O) :=
    Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have hω_dvd := omega_dvd_Omega_edge n
  have hmd : (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O)) % ω = (m : O) := by
    rw [mod_add_of_omega_dvd hω_dvd, Ordinal.mod_eq_of_lt (natCast_lt_omega0 m)]
  have hlp : limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O)) = Ω * (ω + ((n + 1 : ℕ) : O)) := by
    have h1 := limPart_add_of_omega_dvd (η := (m : O)) hω_dvd
    have h0 : limPart (m : O) = 0 := by
      unfold limPart
      rw [Ordinal.div_eq_zero_of_lt (natCast_lt_omega0 m), mul_zero]
    rw [h1, h0, add_zero]
  obtain ⟨j, hj⟩ := IT_Omega_edge E B n
  have hiota := iotaT_eq L M B hj
  have hchi := chi_edge_eq_one E n
  unfold muBase
  rw [baseΩ_one, muOp, hAD, hdiv]
  change (ω : O) ^ (iotaT stdΩ (baseΩ a) (limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O))) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O))))) +
    (Ω * (ω + ((n + 1 : ℕ) : O)) + (m : O)) % ω) = _
  rw [hlp, hiota, hchi, Nat.cast_one, hmd, add_assoc,
    show (1 : O) + (m : O) = (m : O) + 1 by exact_mod_cast Nat.add_comm 1 m,
    planeMode, modeExp, if_pos (natCast_lt_omega0 m)]

/-- Exact `muBase 1` at every transfinite-mode point `a = plane (n + 1) δ i`
(`n : ℕ`, `ω ≤ δ < a`, `i < a < oneInf stdΩ`). -/
theorem plane_muBase_infinite {n : ℕ} {δ i : O}
    (B : plane (n + 1) δ i < oneInf stdΩ)
    (hω : ω ≤ δ) (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    muBase 1 (plane (n + 1) δ i) = planeMode (plane (n + 1) δ i) n δ := by
  let a := plane (n + 1) δ i
  let L := stdLadder
  have E : IsEps a := plane_eps (n + 1) δ i
  let M := baseLadder (.inr E)
  have aΩ : a < Ω := B.trans (oneInf_lt L)
  obtain ⟨hAD, _⟩ := plane_data (n := n + 1) (δ := δ) (i := i) aΩ D I
  have hdiv : (Ω * (Ω * (ω + ((n + 1 : ℕ) : O)) + δ)) / Ω =
      Ω * (ω + ((n + 1 : ℕ) : O)) + δ :=
    Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have hω_dvd := omega_dvd_Omega_edge n
  have hmd : (Ω * (ω + ((n + 1 : ℕ) : O)) + δ) % ω = δ % ω := mod_add_of_omega_dvd hω_dvd
  have hlp : limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + δ) =
      Ω * (ω + ((n + 1 : ℕ) : O)) + limPart δ := limPart_add_of_omega_dvd hω_dvd
  have hlim_le : limPart δ ≤ δ := le_self_add.trans (limPart_add_mod δ).le
  have hlim_lt : limPart δ < a := hlim_le.trans_lt D
  have hlim_ne : limPart δ ≠ 0 := by
    intro h0
    have h1 := limPart_add_mod δ
    rw [h0, zero_add] at h1
    exact (h1 ▸ Ordinal.mod_lt δ omega0_ne_zero).not_ge hω
  have ha_dvd_edge : a ∣ edge a (n + 1) := by
    rw [edge_succ]
    exact dvd_add_of_dvd (dvd_add_of_dvd (dvd_mul_right a ω) (dvd_mul_right a (n : O))) (dvd_refl a)
  have hIT : ∃ j, IT stdΩ (baseΩ a) j (Ω * (ω + ((n + 1 : ℕ) : O)) + limPart δ)
      (edge a (n + 1) + limPart δ) := by
    refine IT_add_lt_base (limPart δ) ?_ ?_ ?_ (IT_Omega_edge E B n) hlim_lt
    · exact aΩ.le.trans (Ordinal.le_mul_left Ω (omega0_pos.trans_le le_self_add))
    · exact (mul_pos (L.pos 1) (omega0_pos.trans_le le_self_add)).ne'
    · intro q hq hq0 hqlim
      have hqa : q ≤ a := (hqlim.trans_lt hlim_lt).le
      have hqΩ : q ≤ Ω := hqa.trans aΩ.le
      have hq_dvd_Ω : q ∣ Ω := principal_dvd_of_le hq hq0 (L.principal 1) (L.pos 1).ne' hqΩ
      have hq_dvd_a : q ∣ a := principal_dvd_of_le hq hq0 (principal_of_eps E) (one_lt_of_eps E).pos.ne' hqa
      exact ⟨dvd_mul_of_dvd_left hq_dvd_Ω _, dvd_trans hq_dvd_a ha_dvd_edge⟩
  obtain ⟨j, hj⟩ := hIT
  have hiota := iotaT_eq L M B hj
  have hchi : chi (baseΩ a) (edge a (n + 1) + limPart δ) = 0 := by
    rw [chi_add M _ hlim_ne]
    exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
  unfold muBase
  rw [baseΩ_one, muOp, hAD, hdiv]
  change (ω : O) ^ (iotaT stdΩ (baseΩ a) (limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + δ)) +
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω * (ω + ((n + 1 : ℕ) : O)) + δ)))) +
    (Ω * (ω + ((n + 1 : ℕ) : O)) + δ) % ω) = _
  rw [hlp, hiota, hchi, Nat.cast_zero, add_zero, hmd, add_assoc, limPart_add_mod δ,
    planeMode, modeExp, if_neg hω.not_gt]

/-- **Unified Exact `muBase 1` on All Higher Ternary Veblen Planes:**
for every `n : ℕ`, every `δ < a`, and every `i < a` with `a = plane (n + 1) δ i < oneInf stdΩ`,
`muBase 1 a = planeMode a n δ = ω ^ (edge a (n + 1) + modeExp δ)`. -/
theorem plane_muBase {n : ℕ} {δ i : O}
    (B : plane (n + 1) δ i < oneInf stdΩ)
    (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    muBase 1 (plane (n + 1) δ i) = planeMode (plane (n + 1) δ i) n δ := by
  rcases lt_or_ge δ ω with hfin | hinf
  · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hfin
    exact plane_muBase_finite B I
  · exact plane_muBase_infinite B hinf D I

/-! ### Section 2: Exact `lambdaOp` on All Higher Ternary Veblen Planes `plane (n + 1) δ i` -/

/-- **Unified Exact `lambdaOp` on All Higher Ternary Veblen Planes:**
for every `n : ℕ`, every `δ < a`, and every `i < a` with `a = plane (n + 1) δ i < oneInf stdΩ`,
`lambdaOp stdΩ (baseΩ a) a = a * (edge a (n + 1) + δ) + logend i`. -/
theorem plane_lambda {n : ℕ} {δ i : O}
    (B : plane (n + 1) δ i < oneInf stdΩ)
    (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    let a := plane (n + 1) δ i
    lambdaOp stdΩ (baseΩ a) a = a * (edge a (n + 1) + δ) + logend i := by
  intro a
  have E : IsEps a := plane_eps (n + 1) δ i
  have P : 0 < a := (one_lt_of_eps E).pos
  have AI : a < infOp 1 := by rwa [infOp_one]
  obtain ⟨hAD, hZ⟩ := plane_data (n := n + 1) (δ := δ) (i := i) (B.trans (oneInf_lt stdLadder)) D I
  have hN : argD stdΩ a ≠ 0 := by
    rw [hAD]
    exact (mul_pos Ω₁_pos ((mul_pos Ω₁_pos (omega0_pos.trans_le le_self_add)).trans_le le_self_add)).ne'
  have hT : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1 : O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have hMU : muOp stdΩ (baseΩ a) a = (ω : O) ^ (edge a (n + 1) + modeExp δ) := by
    simpa only [muBase, baseΩ_one, planeMode] using plane_muBase B D I
  have hv : (ω : O) ∣ a := principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne'
    (principal_of_eps E) P.ne' (omega0_le_of_opow_self E)
  have hW_edge : (ω : O) ∣ edge a (n + 1) := by
    rw [edge_succ]
    exact dvd_add_of_dvd (dvd_add_of_dvd (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_left hv _)) hv
  rw [(lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) hT hN).2, hZ, hMU]
  rcases lt_or_ge δ ω with hfin | hinf
  · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 hfin
    rw [modeExp, if_pos (natCast_lt_omega0 m), ← Nat.cast_succ,
      rhoOp_eq (k := m + 1) hW_edge (by rw [mu_log_pow]),
      chi_edge_eq_one E n, Nat.add_sub_cancel, baseΩ_zero]
  · have hω_dvd_lim : (ω : O) ∣ limPart δ := dvd_mul_right ω (δ / ω)
    have hW_sum : (ω : O) ∣ edge a (n + 1) + limPart δ := dvd_add_of_dvd hW_edge hω_dvd_lim
    have hlim_le : limPart δ ≤ δ := le_self_add.trans (limPart_add_mod δ).le
    have hlim_lt : limPart δ < a := hlim_le.trans_lt D
    have hlim_ne : limPart δ ≠ 0 := by
      intro h0
      have h1 := limPart_add_mod δ
      rw [h0, zero_add] at h1
      exact (h1 ▸ Ordinal.mod_lt δ omega0_ne_zero).not_ge hinf
    have hchi0 : chi (baseΩ a) (edge a (n + 1) + limPart δ) = 0 := by
      rw [chi_add (baseLadder (.inr E)) _ hlim_ne]
      exact chi_of_lt (by simpa only [baseΩ_zero] using hlim_lt)
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt δ omega0_ne_zero)
    have hδ_eq : δ = limPart δ + (k : O) := by rw [← hk, limPart_add_mod]
    rw [modeExp, if_neg hinf.not_gt, hδ_eq, ← add_assoc,
      rhoOp_eq (k := k) hW_sum (by rw [mu_log_pow]),
      hchi0, Nat.sub_zero, baseΩ_zero, add_assoc]

/-! ### Section 3: Exact Repaired-Wilken Global Wall on All Higher Ternary Veblen Planes -/

private theorem local_small_grid_tail {a δ r : O} (E : IsEps a) (AH : a ≤ towerID 1)
    (D : δ < a) (R : r < a) (P : 0 < a * δ + r) :
    LocalValue a (a * δ + r)
      (a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total) := by
  intro s S X
  rcases eq_zero_or_pos δ with rfl | hδp
  · rw [mul_zero, zero_add] at P X ⊢
    have hlog0 : logend (0 : O) = 0 := by simp [logend]
    rw [hlog0, empty_tracking_zero_total, zero_add]
    have hlt : s.x < a := X ▸ R
    rw [erased_tail_evaluates_globally E AH s S hlt, X]
  · exact repaired_singleton_grid_and_small_tail_uncond E AH δ D r R hδp s S X

private theorem one_add_eq_modeExp (δ : O) : 1 + δ = modeExp δ := by
  unfold modeExp
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.1 h
    exact_mod_cast Nat.add_comm 1 m
  · have hω : ω ≤ δ := le_of_not_gt h
    calc (1 : O) + δ = 1 + (ω + (δ - ω)) := by rw [Ordinal.add_sub_cancel_of_le hω]
      _ = (1 + ω) + (δ - ω) := by rw [add_assoc]
      _ = ω + (δ - ω) := by rw [isPrincipal_add_omega0.add_eq_right one_lt_omega0]
      _ = δ := Ordinal.add_sub_cancel_of_le hω

/-- **Exact Repaired-Wilken Global Wall on All Higher Ternary Veblen Planes:**
for every `n : ℕ`, every `δ < a`, and every `i < a` with `a = plane (n + 1) δ i < towerID 1`,
`(trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + a * (edge a (n + 1) + modeExp δ)
  + (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total`. -/
theorem plane_wall {n : ℕ} {δ i : O}
    (H : plane (n + 1) δ i < towerID 1)
    (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    let a := plane (n + 1) δ i
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (edge a (n + 1) + modeExp δ) +
        (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total := by
  intro a
  have E : IsEps a := plane_eps (n + 1) δ i
  have ap : 0 < a := (one_lt_of_eps E).pos
  have B : a < oneInf stdΩ := H.trans (towerID_lt_W 1)
  have hlog_i_lt : logend i < a := (logend_le_self i).trans_lt I
  have hLo : 1 < muBase 1 a := by
    rw [plane_muBase B D I, planeMode]
    exact one_lt_opow.2 ⟨one_lt_omega0,
      ((mul_pos ap omega0_pos).trans_le (le_self_add.trans le_self_add)).ne'⟩
  have hx_lt : a * δ + logend i < a * a := by
    have h1 : a * δ + logend i < a * (δ + 1) := by
      rw [mul_add_one]; exact (add_lt_add_iff_left _).2 hlog_i_lt
    have h2 : δ + 1 < a := (principal_of_eps E) D (one_lt_of_eps E)
    exact h1.trans ((isNormal_mul_right ap).strictMono h2)
  have hZ : a * δ + logend i = 0 →
      a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total = 0 := by
    intro hz
    have h1 := add_eq_zero_iff.1 hz
    have hδ0 : δ = 0 := (mul_eq_zero.1 h1.1).resolve_left ap.ne'
    rw [hδ0, h1.2, mul_zero, show logend (0 : O) = 0 by simp [logend],
      empty_tracking_zero_total, add_zero, add_zero]
  have hL := edge_local E H.le hx_lt hZ (local_small_grid_tail E H.le D hlog_i_lt) n
  have hstep : a * (edge a (n + 1) + 1) + a * δ = a * (edge a (n + 1) + modeExp δ) := by
    rw [← mul_add, add_assoc, one_add_eq_modeExp]
  rw [add_assoc, add_assoc]
  apply wall_of_local E H hLo
  intro s S X
  have hX' : s.x = a * edge a (n + 1) + (a * δ + logend i) := by
    rw [X, plane_lambda B D I, mul_add, add_assoc]
  have hval := hL s S hX'
  rw [hval, ← add_assoc (a * (edge a (n + 1) + 1)), ← add_assoc (a * (edge a (n + 1) + 1)),
    hstep, add_assoc]

/-- Exact `% a` remainder of the repaired-Wilken global wall on every higher plane point
`a = plane (n + 1) δ i < towerID 1`. -/
theorem plane_wall_mod {n : ℕ} {δ i : O}
    (H : plane (n + 1) δ i < towerID 1)
    (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    let a := plane (n + 1) δ i
    (trackingPair [] a).total % a =
      (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total := by
  intro a
  have E : IsEps a := plane_eps (n + 1) δ i
  have hPrior := trackingPair_empty_total_lt_eps_of_le_BHO E H.le
  have hrem_lt : (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total < a :=
    (principal_of_eps E) (hPrior _ ((logend_le_self δ).trans_lt D))
      (hPrior _ ((logend_le_self i).trans_lt I))
  have hNuW : fixedOps.nu [a] (muBase 1 a) = a * muBase 1 a :=
    (WilkenBridgeAllEpsBelowBHOWalls.below_BHO_repaired_global_wall_split H E).1
  rw [plane_wall H D I, hNuW, add_assoc (a * muBase 1 a + a * (edge a (n + 1) + modeExp δ)),
    ← mul_add, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrem_lt]

/-! ### Section 4: Unconditional Native-vs-Repaired Bridge on All Higher Ternary Veblen Planes -/

/-- **Unconditional Native-vs-Repaired `κ`/`μ`/`ν`/`a`-Grid Bridge on All Higher Ternary Veblen Planes:**
for every `R : Rows` presenting `(· ≤ 2)`, every `n : ℕ`, every `δ < a`, and every `i < a` with
`a = plane (n + 1) δ i < towerID 1`:
- exact `κ` agreement (`kappaVal R a = fixedOps.kappa [] a = a`),
- exact Wilken `muBase 1 a = planeMode a n δ` and unconditional lower/upper bounds
  `planeMode a n δ ≤ muVal R a < nextEps a`,
- full common-domain `ν` agreement `∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ`,
- exact repaired-Wilken global wall closed form,
- unconditional `a`-grid lower bound `(trackingPair [] a).total / a ≤ lhVal a / a`, and
- sharp `μ`-equality equivalences `muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a
  ↔ lhVal a < (trackingPair [] a).total + a`. -/
theorem plane_native_repaired_bridge {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} {δ i : O}
    (H : plane (n + 1) δ i < towerID 1)
    (D : δ < plane (n + 1) δ i) (I : i < plane (n + 1) δ i) :
    let a := plane (n + 1) δ i
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muBase 1 a = planeMode a n δ ∧
    planeMode a n δ ≤ muVal R a ∧
    muVal R a < nextEps a ∧
    (∀ ξ ≤ muBase 1 a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    (trackingPair [] a).total =
      fixedOps.nu [a] (muBase 1 a) + a * (edge a (n + 1) + modeExp δ) +
        (trackingPair [] (logend δ)).total + (trackingPair [] (logend i)).total ∧
    (trackingPair [] a).total / a ≤ lhVal a / a ∧
    (muVal R a = muBase 1 a ↔ lhVal a / a = (trackingPair [] a).total / a) ∧
    (muVal R a = muBase 1 a ↔ lhVal a < (trackingPair [] a).total + a) ∧
    (muBase 1 a < muVal R a ↔ (trackingPair [] a).total + a ≤ lhVal a) := by
  intro a
  have E : IsEps a := plane_eps (n + 1) δ i
  have B : a < oneInf stdΩ := H.trans (towerID_lt_W 1)
  have hMu := plane_muBase B D I
  have hWall := plane_wall H D I
  obtain ⟨hK, hKW, hMuLe, hMuLt, hNu, hDiv, hIffDiv, hIffAdd, hIffStrict, _⟩ :=
    all_eps_below_BHO_wall_grid_dichotomy hR H E
  exact ⟨hK, hKW, hMu, hMu ▸ hMuLe, hMuLt, hNu, hWall, hDiv, hIffDiv, hIffAdd, hIffStrict⟩

/-- **Unconditional Exact Repaired-Wall Lower Bound on All Finite-Mode Zero-`logend i` Plane Points:**
for every `n, m : ℕ` and every `i < a` with `a = plane (n + 1) m i < towerID 1` and `logend i = 0`
(covering `i = 0` and every successor `i = j + 1`), unconditionally:
`(trackingPair [] a).total % a = 0` and `(trackingPair [] a).total ≤ lhVal a`. -/
theorem plane_finite_zero_logend_wall_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {n m : ℕ} {i : O}
    (H : plane (n + 1) (m : O) i < towerID 1)
    (I : i < plane (n + 1) (m : O) i) (hi0 : logend i = 0) :
    let a := plane (n + 1) (m : O) i
    (trackingPair [] a).total % a = 0 ∧ (trackingPair [] a).total ≤ lhVal a := by
  intro a
  have E : IsEps a := plane_eps (n + 1) (m : O) i
  have B : a < oneInf stdΩ := H.trans (towerID_lt_W 1)
  have hm : (m : O) < a := (natCast_lt_omega0 m).trans (omega_lt_epsilon E)
  obtain ⟨_, hZ⟩ := plane_data (n := n + 1) (δ := (m : O)) (i := i) (B.trans (oneInf_lt stdLadder)) hm I
  have hζ : zetaDeg stdΩ a = 0 := hZ.trans hi0
  have hNotLim : ¬ IsSuccLimit (logend (muBase 1 a)) := by
    rw [plane_muBase_finite B I, planeMode, modeExp, if_pos (natCast_lt_omega0 m), mu_log_pow,
      ← add_assoc]
    exact fun hL => (lt_irrefl _ (hL.add_one_lt (lt_add_one _)))
  exact all_eps_below_BHO_succ_zero_zeta_wall_le hR H E hζ hNotLim

/-! ### Section 5: Unconditional 2D Weak-Cycle Agreement Below `second` & Sharpened Reduction -/

/-- Unconditional full 5-way `Agreement R` on every `postBranch δ i < second` (`i < postBranch δ i`)
whose residuals `logend δ` and `logend i` lie below `ε_(φ(2, 0) + ω)`. -/
theorem postBranch_agreement_of_residuals_below_first_band {R : Rows} (hR : presents (· ≤ 2) false R)
    {δ i : O} (B : postBranch δ i < second) (I : i < postBranch δ i)
    (hδ : logend δ < veblen 1 (unit + ω)) (hi : logend i < veblen 1 (unit + ω)) :
    Agreement R (postBranch δ i) :=
  interior_of_residuals hR B I
    (exactWall_and_kappa_below_eps_phi_two_plus_omega hR _ hδ).1
    (exactWall_and_kappa_below_eps_phi_two_plus_omega hR _ hi).1

/-- Unconditional full 5-way `Agreement R` at every transfinite post-diagonal landmark
`postTransfiniteLandmark δ = φ(ω + 1, δ, 0)` with `ω ≤ δ < second` and `logend δ < ε_(φ(2, 0) + ω)`. -/
theorem postTransfiniteLandmark_agreement_of_logend_below_first_band {R : Rows}
    (hR : presents (· ≤ 2) false R)
    {δ : O} (D : δ < second) (hδ : logend δ < veblen 1 (unit + ω)) :
    Agreement R (postTransfiniteLandmark δ) := by
  rw [postTransfiniteLandmark, ← post_eq_V]
  have B : postBranch δ 0 < second := WilkenLocation.landmark_lt D
  have h0 : (0 : O) < postBranch δ 0 := (one_lt_of_eps (WilkenLocation.post_eps δ 0)).pos
  have hlog0 : logend (0 : O) < veblen 1 (unit + ω) := by
    rw [show logend (0 : O) = 0 by simp [logend]]
    exact veblen_pos
  exact postBranch_agreement_of_residuals_below_first_band hR B h0 hδ hlog0

/-- **Sharpened A-R2114 / A-R2131 Reduction:**
`(∀ a ≤ second, ExactWall a)` holds if and only if `ExactWall a` holds for every **non-weak limit
epsilon** `a` in `[ε_(φ(2, 0) + ω), second)`. -/
theorem through_second_iff_nonweak_limit_eps_ge_band {R : Rows} (hR : presents (· ≤ 2) false R) :
    (∀ a ≤ second, ExactWall a) ↔
      ∀ a < second, ¬ WeakCycle R a → IsEps a → (∀ b < a, nextEps b ≠ a) →
        veblen 1 (unit + ω) ≤ a → ExactWall a := by
  rw [through_second_iff_nonweak_limit_eps hR]
  refine ⟨fun H a ha hnw heps hlim hge => H a ha heps hnw ?_ hlim,
    fun H a ha heps hnw _ hlim => ?_⟩
  · have hlt : veblen 1 0 < a :=
      (veblen_right_strictMono 1 (show (0 : O) < unit + ω from
        (veblen_pos : (0 : O) < unit).trans_le le_self_add)).trans_le hge
    exact hlt.ne'
  · rcases lt_or_ge a (veblen 1 (unit + ω)) with hlt | hge
    · exact (exactWall_and_kappa_below_eps_phi_two_plus_omega hR a hlt).1
    · exact H a ha hnw heps hlim hge

/-! ### Section 6: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def n3 : NONote := NONote.ofNat 3
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := nW + n2
private def nW3 : NONote := nW + n3
private def nW2p : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p1 : NONote := nW2p + n1
private def nW2p2 : NONote := nW2p + n2
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWWp1 : NONote := nWW + n1
private def nWWpWp1 : NONote := nWW + nW1

/-- `< ε₀` shadow of `edge`/`modeExp` shifts: `endpoint (ω + 1) = ω + 1`. -/
theorem r1calc_omega_plus_one :
    endpoint nW1.val = nW1.val ∧ intervalCheck nW1 nW1 = true := by decide

/-- `< ε₀` shadow: `endpoint (ω + 2) = ω + 2`. -/
theorem r1calc_omega_plus_two :
    endpoint nW2.val = nW2.val ∧ intervalCheck nW2 nW2 = true := by decide

/-- `< ε₀` shadow: `endpoint (ω + 3) = ω + 3`. -/
theorem r1calc_omega_plus_three :
    endpoint nW3.val = nW3.val ∧ intervalCheck nW3 nW3 = true := by decide

/-- `< ε₀` shadow: `endpoint (ω^2) = ω^2 + 2` and `endpoint (ω^2 + 1) = ω^2 + 1`. -/
theorem r1calc_omega_sq_and_succ :
    endpoint nW2p.val = nW2p2.val ∧ intervalCheck nW2p nW2p2 = true ∧
    endpoint nW2p1.val = nW2p1.val ∧ intervalCheck nW2p1 nW2p1 = true := by decide

/-- `< ε₀` shadow: `endpoint (ω^ω) = ω^ω + ω + 1` and `endpoint (ω^ω + 1) = ω^ω + 1`. -/
theorem r1calc_omega_pow_omega_and_succ :
    endpoint nWW.val = nWWpWp1.val ∧ intervalCheck nWW nWWpWp1 = true ∧
    endpoint nWWp1.val = nWWp1.val ∧ intervalCheck nWWp1 nWWp1 = true := by decide

end R1CalculatorChecks

#print axioms planeMode_finite
#print axioms planeMode_infinite
#print axioms plane_lt_svo
#print axioms plane_lt_towerID_one_of_lt_svo
#print axioms plane_muBase_finite
#print axioms plane_muBase_infinite
#print axioms plane_muBase
#print axioms plane_lambda
#print axioms plane_wall
#print axioms plane_wall_mod
#print axioms plane_native_repaired_bridge
#print axioms plane_finite_zero_logend_wall_le
#print axioms postBranch_agreement_of_residuals_below_first_band
#print axioms postTransfiniteLandmark_agreement_of_logend_below_first_band
#print axioms through_second_iff_nonweak_limit_eps_ge_band
#print axioms r1calc_omega_plus_one
#print axioms r1calc_omega_plus_two
#print axioms r1calc_omega_plus_three
#print axioms r1calc_omega_sq_and_succ
#print axioms r1calc_omega_pow_omega_and_succ

end
end LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
