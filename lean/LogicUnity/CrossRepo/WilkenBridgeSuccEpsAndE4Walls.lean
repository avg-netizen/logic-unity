import LogicUnity.CrossRepo.DotWilkenBridgeExactE4
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorEpsNu
import LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen

/-!
# WILKEN-BRIDGE: Full 4-Way Native / Repaired-Wilken Agreement (Including Terminal Walls)
at `ε₀`, All Successor Epsilons `nextEps a` (`a < BHO`), and `E₄ = φ(ε₀, 0)`

Proves unconditionally for every `R : Rows` with `presents (· ≤ 2) false R`:
1. **Native exact wall for every successor epsilon up to `A` (`native_wall_nextEps_all_A`)**:
   For every `a < A` (including beyond `BHO`), with `c = nextEps a`:
   - `muVal R c = ω`,
   - `lhVal c = kappaVal R c * (ω + 1)`,
   - `lh2 R (nuVal R c (muVal R c)) = lhVal c`.
   Below `BHO` (`a < towerID 1`), `kappaVal R c = c`, so `lhVal c = c * (ω + 1)`.
2. **Repaired-Wilken exact `ζ`, `λ`, and global wall for every successor epsilon (`nextEps_repaired_wall_exact`)**:
   For every `a < infOp 1`, `zetaDeg stdΩ (nextEps a) = 0` and
   `lambdaOp stdΩ (baseΩ (nextEps a)) (nextEps a) = nextEps a`.
   For every `a < towerID 1` (so `c = nextEps a ≤ towerID 1`),
   `(trackingPair [] c).total = c * (ω + 1)`.
3. **Full 4-way agreement at `ε₀` and all successor epsilons `nextEps a` (`a < towerID 1`)**:
   `eps0_full_repaired_comparison` and `nextEps_full_repaired_comparison` establish exact native /
   repaired-Wilken agreement for `κ`, `μ`, full `ν` on `[0, ω]`, exact terminal wall
   `lhVal c = (trackingPair [] c).total = c * (ω + 1)`, and `lh2 R (nuVal R c ω) = lhVal c`
   on an unconditional cofinal-in-`BHO` family of epsilon indices.
4. **Full 4-way agreement at `E₄ = φ(ε₀, 0)` (`e4_full_repaired_comparison`)**:
   With `e = veblen 1 0 = ε₀`, `a = veblen e 0 = φ(ε₀, 0)`:
   - `trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * e, e * (ω + 1))`
     (a genuine depth-`ε₀*(ω+1)` recursive call into the `ε₀` global wall),
   - `(trackingPair [] a).total = roof = a * e * 2 + e * (ω + 1) = e4Value`,
   - `lhVal a = roof = e4Value`,
   - `lh2 R (nuVal R a e) = grid = a * e * 2`, with `lh2 R (nuVal R a e) + lhVal e = lhVal a`
     (strictly below `lhVal a` by the full `ε₀` wall `e * (ω + 1)`),
   - Full 4-way agreement (`κ`, `μ`, full `ν` on `[0, ε₀]`, and `lhVal a = (trackingPair [] a).total`).
-/

namespace LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnKappaIndex (laws)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt isSuccLimit_gamma0_local
  bigTheta_std_two_two_zero_eq_gamma0 bigTheta_std_two_two_zero_lt_oneInf
  lt_veblen_zero_of_lt_gamma0 omega0_lt_gamma0_local)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open NativeMuFirstLevel (nextEps_spec)
open RelativeEdgeStops (addIndec_one relKappa_one_eq boundedExceptions_one wall_of_edge)
open DotWilkenBridgeNativeMu (relLh_one_eq pureMu_eq_omega_at_nextEps pureMuBridge_nextEps)
open DotWilkenBridgeArithmetic (successorEps_band_arg muBase_one_nextEps)
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds
  native_pair_at_mu_omega)
open DotWilkenBridgeSuccessorEpsNu (repaired_nu_full_at_mu_omega)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf
  first_sector_epsilon_grid_identity)
open DotWilkenBridgeGlobalWall (global_epsilon_wall_formula)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope primary_floor)
open DotWilkenBridgeTernaryRepairedWall (repaired_singleton_base)
open DotWilkenBridgeNextEpsilonCone (epsilon_scope_local_principal_before_next)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgeExactE4 (e a start grid mid roof native_e4_bridge_aux
  pure_mu_bridge_e4_base exact_native_e4_value)
open DotWilkenBridgeVeblenAnchors (wilken_mu_at_veblen_zero)
open WilkenBridgeVeblenZeroWalls (veblen_zero_lambda_exact)
open Wilken2021W22Witness (theta0_argD low_theta_eq_opow)
open Wilken2021W40ReferencePolicy (reference_policy)
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W44CanonicalCallGuards (current_quotient_guard)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W84CorrectedGlobalKappaDepth (rootState)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W196RepairedScopeErasure (repaired_erase_above)
open RnSharpGammaZero (e4_source_le e4Value)

noncomputable section
set_option maxHeartbeats 1600000

private theorem gamma0_le_towerID_one : (Γ₀ : O) ≤ towerID 1 := by
  rw [← bigTheta_std_two_two_zero_eq_gamma0, DotWilkenHeight.towerID_eq_thetaSup]
  exact (lt_thetaSup (n := 2) (j := 0) stdLadder (by decide) 2).le

private theorem towerID_one_isEps : IsEps (towerID 1) := by
  rw [DotWilkenHeight.towerID_eq_thetaSup]
  exact HeightTowerLocChains.isEps_thetaSup 1

private theorem nextEps_le_towerID_one {x : O} (hx : x < towerID 1) :
    nextEps x ≤ towerID 1 :=
  nextEps_le_of_lt_eps hx towerID_one_isEps

private theorem nextEps_lt_A_of_lt_towerID_one {x : O} (hx : x < towerID 1) :
    nextEps x < A := by
  have h1 : towerID 1 < A := by
    rw [← HeightChainUpper.index 1]
    exact nativeChainIndex_lt_A 1
  exact (nextEps_le_towerID_one hx).trans_lt h1

/-! ### Section 1: Exact Native Wall for Every Successor Epsilon `nextEps a` (`a < A`) -/

/-- For every `a < A` (including beyond `BHO`), the native component at `c = nextEps a` has
`muVal R c = ω`, exact wall `lhVal c = kappaVal R c * (ω + 1)`, and
`lh2 R (nuVal R c (muVal R c)) = lhVal c`. -/
theorem native_wall_nextEps_all_A {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (xA : x < A) :
    let c := nextEps x
    muVal R c = ω ∧
    lhVal c = kappaVal R c * (ω + 1) ∧
    lh2 R (nuVal R c (muVal R c)) = lhVal c := by
  let c := nextEps x
  have cA : c < A := HeightStopsExactKappaAlpha1Plus.nextEps_lt_A hR xA
  have ep : (ω : O) ^ c = c := nextEps_isEps x
  obtain ⟨c1, ci⟩ := admissible_epsilon ep
  have hμ : muVal R c = ω := pureMu_eq_omega_at_nextEps hR xA
  have hbounds := terminal_wall_omega_bounds hR cA ep hμ
  have hpair : R 2 (kappaVal R c * ω) (kappaVal R c * (ω + 1)) :=
    native_pair_at_mu_omega hR cA ep hμ
  have Kpos : 0 < kappaVal R c := zero_lt_one.trans (native_kappa_gt_one hR cA ep)
  have Kle : kappaVal R c ≤ kappaVal R c * ω := Ordinal.le_mul_left _ omega0_pos
  have hlt_core : kappaVal R c * (ω + 1) < Alexander313.Carlson.coreBound :=
    hbounds.1.trans_lt (lhVal_lt_coreBound cA)
  have hK_core : kappaVal R c < Alexander313.Carlson.coreBound := kappaVal_lt_coreBound hR cA
  have hKw_core : kappaVal R c * ω < Alexander313.Carlson.coreBound :=
    ((Ordinal.isNormal_mul_right Kpos).strictMono (lt_add_one ω)).trans hlt_core
  have hR1 : R 1 (kappaVal R c) (kappaVal R c * (ω + 1)) :=
    (laws hR).between (kappaVal_spec hR cA).2.1.1 (Kle.trans (mul_le_mul_right (lt_add_one ω).le _))
      hbounds.1
  have hrel1 : DotAnswerCoreWall.rel1 1 (kappaVal R c) (kappaVal R c * ω + kappaVal R c) := by
    rw [← mul_add_one]
    exact (DotWilkenHeightPure.native_pure hR (by decide) le_rfl hK_core hlt_core).1.2 hR1
  have hrel2 : DotAnswerCoreWall.rel2 1 (kappaVal R c * ω) (kappaVal R c * ω + kappaVal R c) := by
    rw [← mul_add_one]
    exact (DotWilkenHeightPure.native_pure hR (by decide) (by decide) hKw_core hlt_core).2.2 hpair
  have htop : ∀ η < c, (1 : O) * (ω : O) ^ η = η → η ≤ x := by
    intro η ηc fx
    rw [one_mul] at fx
    exact le_of_not_gt fun hxη => (nextEps_spec x).2.2 η hxη ηc fx
  have hfix : (1 : O) * (ω : O) ^ c = c := by rw [one_mul, ep]
  have hkap : RelativeKappaWallRecurrence.relKappa 1 c = kappaVal R c := relKappa_one_eq hR cA
  have hwall_rel := wall_of_edge (ν := kappaVal R c * ω) addIndec_one hfix
    (fun η hη => boundedExceptions_one hR (hη.trans cA))
    (lt_nextEps x) htop
    (by rw [hkap]; exact dvd_mul_right _ _)
    (by rw [hkap]; exact Kle)
    (by rw [hkap]; exact hrel1)
    (by rw [hkap]; exact hrel2)
  have hwall : lhVal c = kappaVal R c * (ω + 1) := by
    rw [← relLh_one_eq hR cA, hwall_rel, hkap, mul_add_one]
  have hnu : nuVal R c (muVal R c) = kappaVal R c * ω := by
    rw [hμ]
    exact native_nu_omega_exact hR cA ep hμ
  have hN := nuVal_mem_nuSet hR c1 cA ci (le_rfl : muVal R c ≤ muVal R c)
  have hlh2_ge : kappaVal R c * (ω + 1) ≤ lh2 R (nuVal R c (muVal R c)) :=
    (isLhK_two_lh2_of_mem_compI hR cA hN.1).2 _ (hnu.symm ▸ hpair)
  have hlh2_le : lh2 R (nuVal R c (muVal R c)) ≤ lhVal c :=
    (nuVal_le_lh2_le_lhVal hR c1 cA ci le_rfl).2.1
  exact ⟨hμ, hwall, le_antisymm hlh2_le (hwall.symm ▸ hlh2_ge)⟩

/-- Below `BHO`, every successor epsilon `c = nextEps x` (`x < towerID 1`) has fixed `κ`,
`μ = ω`, and exact wall `lhVal c = lh2 R (nuVal R c ω) = c * (ω + 1)`. -/
theorem native_wall_nextEps_before_BHO {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (xH : x < towerID 1) :
    let c := nextEps x
    kappaVal R c = c ∧
    muVal R c = ω ∧
    lhVal c = c * (ω + 1) ∧
    lh2 R (nuVal R c (muVal R c)) = c * (ω + 1) := by
  let c := nextEps x
  have cH : c ≤ towerID 1 := nextEps_le_towerID_one xH
  have xA : x < A := xH.trans (by rw [← HeightChainUpper.index 1]; exact nativeChainIndex_lt_A 1)
  have hkap : kappaVal R c = c :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (HeightChainUpper.index 1 ▸ cH) (nextEps_isEps x)
  obtain ⟨hμ, hwall, hlh2⟩ := native_wall_nextEps_all_A hR xA
  rw [hkap] at hwall
  exact ⟨hkap, hμ, hwall, hlh2.trans hwall⟩

/-! ### Section 2: Repaired Wilken `ζ`, `λ`, and Exact Global Wall for Every Successor Epsilon -/

private theorem band_dom_of_lt_oneInf {t : O} (ht : t < oneInf stdΩ) :
    stdΩ 1 + t < thetaLimSup stdΩ 1 := by
  have tΩ : t < stdΩ 1 := ht.trans (oneInf_lt stdLadder)
  have D : TLim stdΩ 1 (stdΩ 1) := by
    rw [← thetaLim_zero stdLadder 1]
    exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))
  exact dom_add stdLadder D tΩ
    (stdLadder.principal 2 (stdLadder.lt_succ 1) (tΩ.trans (stdLadder.lt_succ 1)))

/-- For every `x < infOp 1`, the successor epsilon `c = nextEps x` has `zetaDeg stdΩ c = 0`. -/
theorem nextEps_zetaDeg_zero {x : O} (hx : x < infOp 1) :
    zetaDeg stdΩ (nextEps x) = 0 := by
  let c := nextEps x
  have hxW : x < oneInf stdΩ := by rwa [← infOp_one]
  obtain ⟨t, tx, heval, hargD, hcW⟩ := successorEps_band_arg hxW
  have htW : t < oneInf stdΩ := tx.trans_lt hxW
  have dom : stdΩ 1 + t < thetaLimSup stdΩ 1 := band_dom_of_lt_oneInf htW
  have harg0 : arg0 stdΩ c = stdΩ 1 + t := by
    change arg0 stdΩ (nextEps x) = stdΩ 1 + t
    rw [← heval]
    exact arg0_thetaLim stdLadder dom
  have hargE : argE stdΩ c = t := by
    have hsum := argD_add_argE (Ω := stdΩ) c
    rw [hargD, harg0] at hsum
    exact add_left_cancel hsum
  rw [zetaDeg_eq_zero_iff, hargD, hargE]
  by_cases ht0 : t = 0
  · exact Or.inr (Or.inl ht0)
  by_cases hlast : (lastSplit t).2 = 1
  · exact Or.inr (Or.inr hlast)
  left
  -- `t` is a limit ordinal; if `¬ IsSupPt stdΩ (stdΩ 1) t`, then `supBelow stdΩ (stdΩ 1) t`
  -- is an epsilon number `≤ x` strictly above `t`, giving a candidate `≤ x` for `thetaLim stdΩ 0 (stdΩ 1 + t) = nextEps x`.
  by_contra hnot
  unfold IsSupPt at hnot
  push Not at hnot
  obtain ⟨σ0, hσ0t, ht_lt⟩ := hnot
  have hlt_c : ∀ s < t, thetaLim stdΩ 0 (stdΩ 1 + s) < c := by
    intro s hs
    have ds := band_dom_of_lt_oneInf (hs.trans htW)
    have hstar : starLim stdΩ 0 (stdΩ 1 + s) < c := by
      have hsΩ : s < stdΩ 1 := (hs.trans htW).trans (oneInf_lt stdLadder)
      have O1T : TLim stdΩ 1 (stdΩ 1) := by
        rw [← thetaLim_zero stdLadder 1]
        exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))
      have hst := starLim_add_low stdLadder O1T hsΩ
      rw [starLim_Omega1 stdLadder, zero_max] at hst
      exact hst.trans_lt (hs.trans (tx.trans_lt (lt_nextEps x)))
    change thetaLim stdΩ 0 (stdΩ 1 + s) < nextEps x
    rw [← heval]
    exact thetaLim_lt_of_lt stdLadder ds dom ((add_lt_add_iff_left _).2 hs) (heval.symm ▸ hstar)
  have hle_x : ∀ s < t, thetaLim stdΩ 0 (stdΩ 1 + s) ≤ x := by
    intro s hs
    have ds := band_dom_of_lt_oneInf (hs.trans htW)
    have eps_s : IsEps (thetaLim stdΩ 0 (stdΩ 1 + s)) :=
      ((thetaLim_epsilon_iff stdLadder ds).2 le_self_add).1
    exact le_of_not_gt fun hgt => (nextEps_spec x).2.2 _ hgt (hlt_c s hs) eps_s
  let b : O := ⨆ s : Set.Iio t, thetaLim stdΩ 0 (stdΩ 1 + s.1)
  have hsb : ∀ s < t, thetaLim stdΩ 0 (stdΩ 1 + s) ≤ b :=
    fun s hs => Ordinal.le_iSup (fun u : Set.Iio t => thetaLim stdΩ 0 (stdΩ 1 + u.1)) ⟨s, hs⟩
  have hbx : b ≤ x := Ordinal.iSup_le fun u => hle_x u.1 u.2
  have htb : t < b := ht_lt.trans_le (hsb σ0 hσ0t)
  have hb1 : (1 : O) < b := by
    have d0 := band_dom_of_lt_oneInf (hσ0t.trans htW)
    have eps0 := (thetaLim_epsilon_iff stdLadder d0).2 le_self_add
    exact (stdΩ_zero ▸ eps0.2 : (1 : O) < thetaLim stdΩ 0 (stdΩ 1 + σ0)).trans_le (hsb σ0 hσ0t)
  have hbE : IsEps b := by
    apply le_antisymm _ (right_le_opow b one_lt_omega0)
    have hbL : Order.IsSuccLimit b := by
      refine Ordinal.isSuccLimit_iff.2 ⟨(zero_lt_one.trans hb1).ne', ?_⟩
      intro y hy
      obtain ⟨u, hu⟩ := (Ordinal.lt_iSup_iff).1 hy.lt
      have du := band_dom_of_lt_oneInf (u.2.trans htW)
      have epsu : IsEps (thetaLim stdΩ 0 (stdΩ 1 + u.1)) :=
        ((thetaLim_epsilon_iff stdLadder du).2 le_self_add).1
      have hsucc : Order.succ y < thetaLim stdΩ 0 (stdΩ 1 + u.1) :=
        (isSuccLimit_of_eps epsu).succ_lt hu
      exact hy.2 (Order.lt_succ y) (hsucc.trans_le (hsb u.1 u.2))
    rw [(Ordinal.isNormal_opow one_lt_omega0).apply_of_isSuccLimit hbL]
    refine Ordinal.iSup_le fun y => ?_
    obtain ⟨u, hu⟩ := (Ordinal.lt_iSup_iff).1 y.2
    have du := band_dom_of_lt_oneInf (u.2.trans htW)
    have epsu : IsEps (thetaLim stdΩ 0 (stdΩ 1 + u.1)) :=
      ((thetaLim_epsilon_iff stdLadder du).2 le_self_add).1
    exact (((opow_lt_opow_iff_right one_lt_omega0).2 hu).trans_eq epsu).le.trans (hsb u.1 u.2)
  have hbΩ : b < stdΩ 1 := (hbx.trans_lt hxW).trans (oneInf_lt stdLadder)
  obtain ⟨n, hn, hd⟩ := lt_thetaLimSup_iff.1 dom
  have heq : ∀ ξ ≤ stdΩ 1 + t, thetaLim stdΩ 0 ξ = theta stdΩ n 0 ξ :=
    fun ξ hξ => thetaLim_eq stdLadder hn (hξ.trans_lt hd)
  have cand : Candidate stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 + t) b := by
    refine ⟨hbΩ, ?_, ?_⟩
    · intro y hy
      induction hy with
      | lowΩ h => exact fun _ => h.trans (stdΩ_zero ▸ hb1)
      | lowβ h => exact fun _ => h
      | add _ _ ih1 ih2 =>
        exact fun hyΩ => principal_of_eps hbE (ih1 (le_self_add.trans_lt hyΩ))
          (ih2 (le_add_self.trans_lt hyΩ))
      | @high k ξ hk hkn _ _ _ =>
        exact fun h => (h.not_ge ((stdLadder.strictMono.monotone (by omega)).trans
          (Omega_le_theta hkn stdLadder))).elim
      | @self ξ hξ _ hs =>
        intro _
        rw [← heq ξ hξ.le]
        by_cases hξΩ : ξ < stdΩ 1
        · rw [low_theta_eq_opow stdLadder 0 ξ hξΩ]
          have hl : log ω (stdΩ 0) < b := (log_le_self _ _).trans_lt (stdΩ_zero ▸ hb1)
          have ye := hs hξΩ
          have ex : expoT (log ω (stdΩ 0)) ξ < b := by
            by_cases ht' : EpsTail (ω ^ log ω (stdΩ 0)) ξ
            · rw [expoT_of_tail ht', ← Order.succ_eq_add_one]
              exact (isSuccLimit_of_eps hbE).succ_lt ye
            · rw [expoT_of_not_tail ht']
              exact principal_of_eps hbE hl ye
          exact ((opow_lt_opow_iff_right one_lt_omega0).2 ex).trans_eq hbE
        · have rr : stdΩ 1 + (ξ - stdΩ 1) = ξ := Ordinal.add_sub_cancel_of_le (le_of_not_gt hξΩ)
          have st : ξ - stdΩ 1 < t := (add_lt_add_iff_left _).1 (rr ▸ hξ)
          rw [← rr]
          -- We need strict `< b`, which follows because `t` is a limit so `ξ - stdΩ 1 + 1 < t`.
          have st1 : ξ - stdΩ 1 + 1 < t := by
            have htL : Order.IsSuccLimit t := by
              obtain ⟨p, q, hsp⟩ : ∃ p q, IsLastSplit p q t := ⟨_, _, lastSplit_spec ht0⟩
              obtain ⟨g, hg⟩ := principal_eq_opow hsp.2.1 hsp.2.2.1
              have hg0 : g ≠ 0 := by
                intro h0
                apply hlast
                rw [lastSplit_eq hsp, ← hg, h0, opow_zero]
              have hq1 : 1 < q := hg ▸ (one_lt_omega0.trans_le (left_le_opow ω (pos_iff_ne_zero.2 hg0)))
              rw [hsp.1]
              exact Ordinal.isSuccLimit_add p (isSuccLimit_of_isPrincipal_add hq1 hsp.2.1)
            exact htL.add_one_lt st
          have ds1 := band_dom_of_lt_oneInf (st1.trans htW)
          have ds := band_dom_of_lt_oneInf (st.trans htW)
          have hstar' : starLim stdΩ 0 (stdΩ 1 + (ξ - stdΩ 1)) < thetaLim stdΩ 0 (stdΩ 1 + (ξ - stdΩ 1 + 1)) := by
            have hsΩ : ξ - stdΩ 1 < stdΩ 1 := (st.trans htW).trans (oneInf_lt stdLadder)
            have O1T : TLim stdΩ 1 (stdΩ 1) := by
              rw [← thetaLim_zero stdLadder 1]
              exact .high le_rfl (stdLadder.pos 3) (.lowΩ (stdLadder.pos 1))
            have hst' := starLim_add_low stdLadder O1T hsΩ
            rw [starLim_Omega1 stdLadder, zero_max] at hst'
            exact hst'.trans_lt ((lt_add_one _).trans (lt_thetaLim_add stdLadder (dvd_refl _)
              ((st1.trans htW).trans (oneInf_lt stdLadder)) ds1))
          have hlt' : thetaLim stdΩ 0 (stdΩ 1 + (ξ - stdΩ 1)) < thetaLim stdΩ 0 (stdΩ 1 + (ξ - stdΩ 1 + 1)) :=
            thetaLim_lt_of_lt stdLadder ds ds1 ((add_lt_add_iff_left _).2 (lt_add_one _)) hstar'
          exact hlt'.trans_le (hsb _ st1)
    · have hz : Hull stdΩ n 0 (theta stdΩ n) (theta stdΩ n 0) (stdΩ 1 + t) b (theta stdΩ n 1 0) :=
        Hull.high (by decide) hn (stdLadder.pos 3) (Hull.lowΩ (stdLadder.pos 0))
      rw [theta_zero hn stdLadder] at hz
      exact Hull.add hz (Hull.lowβ htb)
  have hcb : c ≤ b := by
    change nextEps x ≤ b
    rw [← heval]
    exact (heq _ le_rfl).trans_le (theta_le_of_candidate (by omega) cand)
  exact (lt_nextEps x).not_ge (hcb.trans hbx)

/-- Exact Wilken `λ`-value at every successor epsilon `c = nextEps x` (`x < infOp 1`):
`lambdaOp stdΩ (baseΩ c) c = c`. -/
theorem nextEps_lambdaOp_exact {x : O} (hx : x < infOp 1) :
    let c := nextEps x
    lambdaOp stdΩ (baseΩ c) c = c := by
  let c := nextEps x
  have hxW : x < oneInf stdΩ := by rwa [← infOp_one]
  obtain ⟨_, _, _, hargD, hcW⟩ := successorEps_band_arg hxW
  have hargD_ne : argD stdΩ c ≠ 0 := hargD.symm ▸ (stdLadder.pos 1).ne'
  have hzeta : zetaDeg stdΩ c = 0 := nextEps_zetaDeg_zero hx
  let M := baseLadder (.inr (nextEps_isEps x))
  have hIT : IT stdΩ (baseΩ c) 1 (stdΩ 1) c := by
    have h0 := IT.theta (Ω := stdΩ) (Ωα := baseΩ c) (k := 0)
      (TLim_dom stdLadder (.lowΩ (stdLadder.pos 0)) (Nat.zero_le 1) (stdLadder.pos 3))
      (IT.zero M)
    rw [thetaLim_zero stdLadder 1, thetaLim_zero M 0, baseΩ_zero] at h0
    exact h0
  have hiota : iotaT stdΩ (baseΩ c) (stdΩ 1) = c :=
    iotaT_eq stdLadder M (by simpa [baseΩ_zero] using hcW) hIT
  change lambdaOp stdΩ (baseΩ c) c = c
  rw [lambdaOp_of_eps hargD_ne, hargD, hiota, hzeta, add_zero]

/-- Exact repaired-Wilken global wall at every successor epsilon `c = nextEps x` (`x < towerID 1`):
`(trackingPair [] c).total = c * (ω + 1)`. -/
theorem nextEps_repaired_wall_exact {x : O} (xH : x < towerID 1) :
    let c := nextEps x
    fixedOps.kappa [] c = c ∧
    muBase 1 c = ω ∧
    (∀ ξ ≤ ω, fixedOps.nu [c] ξ = c * (1 + ξ)) ∧
    trackingPair [c] (lambdaOp stdΩ (baseΩ c) c) = (c, 0) ∧
    (trackingPair [] c).total = c * (ω + 1) := by
  let c := nextEps x
  have cH : c ≤ towerID 1 := nextEps_le_towerID_one xH
  have cE : IsEps c := nextEps_isEps x
  have xI : x < infOp 1 := eps_first_sector_bho_inf xH.le
  have cI : c < infOp 1 := eps_first_sector_bho_inf cH
  have hkap : fixedOps.kappa [] c = c := first_sector_epsilon_grid_identity cE cH
  have hμ : muBase 1 c = ω := muBase_one_nextEps xI
  have hnu : ∀ ξ ≤ ω, fixedOps.nu [c] ξ = c * (1 + ξ) := by
    intro ξ hξ
    have H := repaired_nu_full_at_mu_omega cE cI hμ hξ
    rwa [hkap] at H
  have hlam : lambdaOp stdΩ (baseΩ c) c = c := nextEps_lambdaOp_exact xI
  let S := singletonScope c cE cI
  have hcap : S.stack.cap = c := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ c) c = c
    rw [primary_floor, baseΩ_one, hlam]
  let s : State primaryBlock := ⟨S.stack, c, S.legal, hcap.ge, lt_infOp (.inr cE)⟩
  have hpair : trackingPair [c] (lambdaOp stdΩ (baseΩ c) c) = (c, 0) := by
    rw [hlam]
    exact (tracking_pair_from_state s (by change [c] ≠ []; simp)).trans
      (repaired_singleton_base cE cH s rfl rfl)
  have hwall : (trackingPair [] c).total = c * (ω + 1) := by
    rw [global_epsilon_wall_formula cE cI (hμ.symm ▸ one_lt_omega0), hkap, hμ, hnu ω le_rfl,
      one_add_omega0, hpair]
    simp only [Pair.total, add_zero]
    have habs : c + (c * ω + c) = c * ω + c := by
      rw [← add_assoc]
      have h1 : c + c * ω = c * ω := by
        rw [← mul_one_add, one_add_omega0]
      rw [h1]
    rw [habs, ← mul_add_one]
  exact ⟨hkap, hμ, hnu, hpair, hwall⟩

/-- **Full 4-way native / repaired-Wilken agreement (including terminal walls) at every successor
epsilon `c = nextEps x` with `x < towerID 1`** (an unconditional cofinal-in-`BHO` family). -/
theorem nextEps_full_repaired_comparison {R : Rows} (hR : presents (· ≤ 2) false R)
    {x : O} (xH : x < towerID 1) :
    let c := nextEps x
    kappaVal R c = fixedOps.kappa [] c ∧
    fixedOps.kappa [] c = c ∧
    muVal R c = muBase 1 c ∧
    muBase 1 c = ω ∧
    (∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ) ∧
    lhVal c = (trackingPair [] c).total ∧
    (trackingPair [] c).total = c * (ω + 1) ∧
    lh2 R (nuVal R c (muVal R c)) = lhVal c := by
  let c := nextEps x
  have cA : c < A := nextEps_lt_A_of_lt_towerID_one xH
  have cE : IsEps c := nextEps_isEps x
  have cH : c ≤ towerID 1 := nextEps_le_towerID_one xH
  have cI : c < infOp 1 := eps_first_sector_bho_inf cH
  obtain ⟨nkap, nμ, nwall, nlh2⟩ := native_wall_nextEps_before_BHO hR xH
  obtain ⟨wkap, wμ, -, -, wwall⟩ := nextEps_repaired_wall_exact xH
  have hnu : ∀ ξ ≤ ω, nuVal R c ξ = fixedOps.nu [c] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR cA cE cH nkap ξ
      (nμ.symm ▸ hξ) (wμ.symm ▸ hξ)
  exact ⟨nkap.trans wkap.symm, wkap, nμ.trans wμ.symm, wμ, hnu, nwall.trans wwall.symm, wwall,
    nlh2.trans nwall.symm⟩

/-- `ε₀ = veblen 1 0 = nextEps 0`. -/
theorem eps0_eq_nextEps_zero : (ε_ (0 : O) : O) = nextEps 0 := by
  apply le_antisymm
  · have hm : nextEps (0 : O) ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using nextEps_isEps (0 : O)
    obtain ⟨ζ, hζ⟩ := hm
    rw [← hζ]
    exact (veblen_right_strictMono 1).monotone zero_le
  · exact nextEps_le_of_lt_eps (zero_lt_one.trans (one_lt_omega0.trans (omega0_lt_epsilon 0)))
      (omega0_opow_epsilon 0)

/-- **Full 4-way native / repaired-Wilken agreement (including terminal walls) at `ε₀`**. -/
theorem eps0_full_repaired_comparison {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e0 : O := ε_ (0 : O)
    kappaVal R e0 = fixedOps.kappa [] e0 ∧
    fixedOps.kappa [] e0 = e0 ∧
    muVal R e0 = muBase 1 e0 ∧
    muBase 1 e0 = ω ∧
    (∀ ξ ≤ ω, nuVal R e0 ξ = fixedOps.nu [e0] ξ) ∧
    lhVal e0 = (trackingPair [] e0).total ∧
    (trackingPair [] e0).total = e0 * (ω + 1) ∧
    lh2 R (nuVal R e0 (muVal R e0)) = lhVal e0 := by
  have zH : (0 : O) < towerID 1 := (one_lt_of_eps towerID_one_isEps).pos
  simpa only [← eps0_eq_nextEps_zero] using nextEps_full_repaired_comparison hR zH

/-! ### Section 3: Exact Native & Repaired-Wilken Full 4-Way Agreement at `E₄ = φ(ε₀, 0)` -/

private theorem e4_e_lt_gamma : e < Γ₀ :=
  veblen_lt_gamma0_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local) isSuccLimit_gamma0_local.bot_lt

private theorem e4_a_lt_gamma : a < Γ₀ :=
  veblen_lt_gamma0_of_lt e4_e_lt_gamma isSuccLimit_gamma0_local.bot_lt

private theorem e4_e_isEps : IsEps e := omega0_opow_epsilon 0

private theorem e4_a_isEps : IsEps a :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt (one_lt_of_eps e4_e_isEps).pos 0)

/-- Exact repaired-Wilken tracking pair on `lambdaOp` at `a = φ(ε₀, 0)`:
`trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * ε₀, ε₀ * (ω + 1))`. -/
theorem e4_repaired_lambda_pair :
    trackingPair [a] (lambdaOp stdΩ (baseΩ a) a) = (a * e, e * (ω + 1)) := by
  have epos : 0 < e := (one_lt_of_eps e4_e_isEps).pos
  have E : IsEps a := e4_a_isEps
  have H : a ≤ towerID 1 := e4_a_lt_gamma.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hlam : lambdaOp stdΩ (baseΩ a) a = a * e :=
    veblen_zero_lambda_exact epos e4_e_lt_gamma
  let T := singletonScope a E ai
  have inside : a * e < infOp a := by
    rw [← hlam]
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) ai
  have hcap : T.stack.cap = a * e := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a = a * e
    rw [primary_floor, baseΩ_one, hlam]
  let s : State primaryBlock := ⟨T.stack, a * e, T.legal, hcap.ge, inside⟩
  have F := tracking_pair_from_state s (by change [a] ≠ []; simp)
  change trackingPair [a] (a * e) = localCountableFix s at F
  rw [hlam, F]
  have ap : 0 < a := (one_lt_of_eps E).pos
  have P0 : (ω : O) ^ (a + e) = a * e := by rw [opow_add, E, e4_e_isEps]
  have P : IsAddPrincipal s.x := by
    change IsAddPrincipal (a * e)
    rw [← P0]
    exact ⟨isPrincipal_add_omega0_opow _, opow_ne_zero _ omega0_pos.ne'⟩
  have upper : a < a * e := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_eps e4_e_isEps) ap
  have ea : e < a := lt_veblen_zero_of_lt_gamma0 e4_e_lt_gamma
  have B : a * e < nextEps a := by
    have cp := nextEps_isEps a
    have al := lt_nextEps a
    exact (epsMult₁₉ cp).1 al (ea.trans al)
  have N : ¬ IsEps s.x := fun he => B.not_ge (nextEps_le_of_lt_eps upper he)
  let J := current_quotient_guard (reference_policy s.stack.bases (s.stack.bases_E s.legal))
    (s.stack.baseE s.legal) (s.stack.countable_base s.legal) upper s.inside P N
  let t := cutCall s _ J.1 J.2
  have htx : t.dst.x = e := by
    change log ω ((a * e) / a) = e
    rw [Ordinal.mul_div_cancel _ ap.ne']
    exact (congrArg (log ω) e4_e_isEps.symm).trans (log_opow one_lt_omega0 e)
  have eI : e < infOp 1 := ea.trans ai
  have eCt : e < ω₁ := ea.trans (s.stack.countable_base s.legal)
  let U : State primaryBlock := ⟨.unit, t.dst.x, trivial,
    by change t.dst.x ≤ infOp primaryBlock.floor; rw [primary_floor, htx]; exact eI.le,
    by change t.dst.x < infOp primaryBlock.floor; rw [primary_floor, htx]; exact eI⟩
  have herase : localCountableFix t.dst = localCountableFix U :=
    repaired_erase_above t.dst.x t.dst U a rfl rfl rfl (htx.symm ▸ ea)
  have hU_eq : localCountableFix U = trackingPair [] e := by
    have hseg : upsilonSeg e = (0, 0) := upsilonSeg_eq_zero_iff.2 (by rwa [upsilon_one])
    rw [trackingPair, if_pos rfl, dif_pos eCt, globalFix_unfold eCt epos.ne']
    have hB : Wilken2021W84CorrectedGlobalKappaDepth.blockOf e eCt = primaryBlock := by
      unfold Wilken2021W84CorrectedGlobalKappaDepth.blockOf primaryBlock
      simp [hseg]
    have hcongr : ∀ (B : Block) (h : B = primaryBlock) (s1 : State B) (s2 : State primaryBlock),
        s1.stack = .unit → s2.stack = .unit → s1.x = s2.x →
        localCountableFix s1 = localCountableFix s2 := by
      rintro _ rfl ⟨st1, x1, l1, c1, i1⟩ ⟨st2, x2, l2, c2, i2⟩ h1 h2 hx
      dsimp only at h1 h2 hx
      subst h1 h2 hx
      rfl
    exact (hcongr _ hB (rootState e eCt) U rfl rfl htx.symm).symm
  have heWall : (trackingPair [] e).total = e * (ω + 1) := by
    have zH : (0 : O) < towerID 1 := (one_lt_of_eps towerID_one_isEps).pos
    have Hw := (nextEps_repaired_wall_exact zH).2.2.2.2
    simpa only [← eps0_eq_nextEps_zero] using Hw
  have k := epsilon_scope_local_principal_before_next (C := primaryBlock) (s := s)
    rfl rfl rfl E H P upper B
  have D := congrArg Prod.snd
    (fixed_log (fun y h => (globalFix y (h.trans primaryBlock.small)).2) s P upper N)
  change (localCountableFix s).2 = (localCountableFix t.dst).total at D
  rw [herase, hU_eq, heWall] at D
  exact Prod.ext k D

/-- Exact repaired-Wilken global wall at `E₄ = φ(ε₀, 0)`:
`(trackingPair [] a).total = roof = a * ε₀ * 2 + ε₀ * (ω + 1)`. -/
theorem e4_repaired_global_wall_exact :
    (trackingPair [] a).total = roof := by
  have epos : 0 < e := (one_lt_of_eps e4_e_isEps).pos
  have E : IsEps a := e4_a_isEps
  have H : a ≤ towerID 1 := e4_a_lt_gamma.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have hkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have hμ : muBase 1 a = e :=
    (wilken_mu_at_veblen_zero epos e4_e_lt_gamma).trans e4_e_isEps
  have hM1 : 1 < muBase 1 a := hμ.symm ▸ one_lt_of_eps e4_e_isEps
  have hnu : fixedOps.nu [a] (muBase 1 a) = a * e := by
    have hR := RnWilken313.presents_rows
    have aA : a < A := e4_a_lt_gamma.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have nkap : kappaVal _ a = a :=
      HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
        (HeightChainUpper.index 1 ▸ H) E
    have nμ : muVal _ a = e := (native_e4_bridge_aux hR).1
    have ea : e < a := lt_veblen_zero_of_lt_gamma0 e4_e_lt_gamma
    have nnu := nuVal_power_exact_of_small hR aA E (nμ.symm ▸ ea) epos (e4_e_isEps.symm ▸ nμ.ge)
    rw [e4_e_isEps, nkap] at nnu
    have hcomm := native_repaired_nu_entire_common_domain hR aA E H nkap e
      nμ.ge hμ.ge
    rw [hμ, ← hcomm, nnu]
  rw [global_epsilon_wall_formula E ai hM1, hkap, hnu, e4_repaired_lambda_pair]
  simp only [Pair.total]
  have ha_lt_ae : a < a * e := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_eps e4_e_isEps) (one_lt_of_eps E).pos
  have haeP : IsPrincipal (· + ·) (a * e) := by
    have P0 : (ω : O) ^ (a + e) = a * e := by rw [opow_add, E, e4_e_isEps]
    exact P0 ▸ isPrincipal_add_omega0_opow _
  have habs : a + a * e = a * e := isPrincipal_add_iff_add_left_eq_self.1 haeP a ha_lt_ae
  calc
    a + (a * e + (a * e + e * (ω + 1)))
        = (a + a * e) + a * e + e * (ω + 1) := by simp only [add_assoc]
    _ = a * e + a * e + e * (ω + 1) := by rw [habs]
    _ = roof := rfl

/-- Exact native terminal wall and `lh2` at `E₄ = φ(ε₀, 0)`:
`lhVal a = roof = e4Value`, while `lh2 R (nuVal R a (muVal R a)) = grid`
(strictly below `lhVal a` by the full `ε₀` wall `lhVal e = e * (ω + 1)`). -/
theorem e4_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal a = roof ∧
    lhVal a = e4Value ∧
    lh2 R (nuVal R a (muVal R a)) = grid ∧
    lh2 R (nuVal R a (muVal R a)) + lhVal e = lhVal a := by
  have aA : a < A := e4_a_lt_gamma.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : (ω : O) ^ a = a := e4_a_isEps
  have epos : 0 < e := (one_lt_of_eps e4_e_isEps).pos
  have ea : e < a := lt_veblen_zero_of_lt_gamma0 e4_e_lt_gamma
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have kap : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (HeightChainUpper.index 1 ▸ (e4_a_lt_gamma.le.trans gamma0_le_towerID_one)) E
  obtain ⟨hμ, sg, gm, mr, r2_sg, r1_gm, r2_mr⟩ := native_e4_bridge_aux hR
  have hgrid_le : grid ≤ lhVal a := by
    have W := (terminal_wall_power_bounds hR aA E epos (e4_e_isEps.trans hμ.symm) (hμ.symm ▸ ea)).1
    have heE : (ω : O) ^ e = e := e4_e_isEps
    simpa only [powerTail, heE, kap, mul_add, add_zero, grid, start] using W
  have hroof_le : roof ≤ lhVal a := by
    have kg : kappaVal R a ≤ grid := by
      rw [kap, grid, start]
      exact (Ordinal.le_mul_left a epos).trans le_self_add
    have h1_kg : R 1 (kappaVal R a) grid :=
      (laws hR).between (kappaVal_spec hR aA).2.1.1 kg hgrid_le
    have h1_mr : R 1 mid roof := RnSerialCalibration.rows2_rows1 hR r2_mr
    have h1_gr : R 1 grid roof := (laws hR).trans r1_gm h1_mr
    exact (kappaVal_spec hR aA).2.1.2 ((laws hR).trans h1_kg h1_gr)
  have hroof_ge : lhVal a ≤ roof := by
    by_contra! hlt
    let Z : Finset O := {start, grid, mid, roof}
    have hZ : ∀ z ∈ Z, z < lhVal a := by
      intro z hz
      rcases (by simpa [Z] using hz : z = start ∨ z = grid ∨ z = mid ∨ z = roof) with
        rfl | rfl | rfl | rfl
      · exact sg.trans (gm.trans (mr.trans hlt))
      · exact gm.trans (mr.trans hlt)
      · exact mr.trans hlt
      · exact hlt
    obtain ⟨f, hf, hfb, _⟩ := covering_lt_of_rowOne hR (kappaVal_spec hR aA).2.1.1 hZ
    have sZ : start ∈ Z := by simp [Z]
    have gZ : grid ∈ Z := by simp [Z]
    have mZ : mid ∈ Z := by simp [Z]
    have rZ : roof ∈ Z := by simp [Z]
    have Y := e4_source_le hR (hf.1 _ sZ _ gZ sg) (hf.1 _ gZ _ mZ gm) (hf.1 _ mZ _ rZ mr)
      (hf.2.2 _ sZ _ gZ r2_sg) (hf.2.1 _ gZ _ mZ r1_gm) (hf.2.2 _ mZ _ rZ r2_mr)
    have C : f start < a := (hfb _ sZ).trans_eq kap
    exact (C.trans_le (Ordinal.le_mul_left a epos)).not_ge Y
  have hwall : lhVal a = roof := le_antisymm hroof_ge hroof_le
  have hnu : nuVal R a (muVal R a) = start := by
    rw [hμ]
    have N := nuVal_power_exact_of_small hR aA E (hμ.symm ▸ ea) epos (e4_e_isEps.symm ▸ hμ.ge)
    rwa [e4_e_isEps, kap] at N
  have hN := nuVal_mem_nuSet hR a1 aA ai (le_rfl : muVal R a ≤ muVal R a)
  have hlh2_ge : grid ≤ lh2 R (nuVal R a (muVal R a)) :=
    (isLhK_two_lh2_of_mem_compI hR aA hN.1).2 grid (hnu.symm ▸ r2_sg)
  have hlh2_le : lh2 R (nuVal R a (muVal R a)) ≤ grid := by
    have hle_roof : lh2 R (nuVal R a (muVal R a)) ≤ roof :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.1.trans_eq hwall
    have hdvd : kappaVal R a ∣ lh2 R (nuVal R a (muVal R a)) :=
      (nuVal_le_lh2_le_lhVal hR a1 aA ai le_rfl).2.2
    rw [kap] at hdvd
    by_contra! hgt
    have hrem : e * (ω + 1) < a := by
      rw [← lhVal_eps0]
      exact (lhVal_lt_kappaVal_of_lt hR ea aA).trans_eq kap
    have hroof_lt : roof < grid + a := (add_lt_add_iff_left grid).2 hrem
    have hgrid_dvd : a ∣ grid := dvd_add (dvd_mul_right a e) (dvd_mul_right a e)
    obtain ⟨q1, hq1⟩ := hgrid_dvd
    obtain ⟨q2, hq2⟩ := hdvd
    rw [hq1, hq2] at hgt
    have hq_lt : q1 < q2 := ((Ordinal.isNormal_mul_right (one_lt_of_eps E).pos).strictMono.lt_iff_lt).1 hgt
    have hge_next : grid + a ≤ lh2 R (nuVal R a (muVal R a)) := by
      rw [hq1, hq2, ← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt hq_lt) a
    exact hroof_lt.not_ge (hge_next.trans hle_roof)
  have hlh2 : lh2 R (nuVal R a (muVal R a)) = grid := le_antisymm hlh2_le hlh2_ge
  refine ⟨hwall, hwall.trans (exact_native_e4_value hR).symm, hlh2, ?_⟩
  rw [hlh2, hwall, lhVal_eps0]
  rfl

/-- **Full 4-way native / repaired-Wilken agreement (including terminal walls) at `E₄ = φ(ε₀, 0)`**. -/
theorem e4_full_repaired_comparison {R : Rows} (hR : presents (· ≤ 2) false R) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = muBase 1 a ∧
    muBase 1 a = e ∧
    (∀ ξ ≤ e, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lhVal a = (trackingPair [] a).total ∧
    (trackingPair [] a).total = roof ∧
    roof = e4Value ∧
    lh2 R (nuVal R a (muVal R a)) = grid ∧
    lh2 R (nuVal R a (muVal R a)) + lhVal e = lhVal a := by
  have aA : a < A := e4_a_lt_gamma.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have E : IsEps a := e4_a_isEps
  have H : a ≤ towerID 1 := e4_a_lt_gamma.le.trans gamma0_le_towerID_one
  have ai : a < infOp 1 := eps_first_sector_bho_inf H
  have nkap : kappaVal R a = a :=
    HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (HeightChainUpper.index 1 ▸ H) E
  have wkap : fixedOps.kappa [] a = a := first_sector_epsilon_grid_identity E H
  have nμ : muVal R a = e := (native_e4_bridge_aux hR).1
  have wμ : muBase 1 a = e := (pure_mu_bridge_e4_base hR).symm.trans nμ
  have hnu : ∀ ξ ≤ e, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    native_repaired_nu_entire_common_domain hR aA E H nkap ξ
      (nμ.symm ▸ hξ) (wμ.symm ▸ hξ)
  obtain ⟨hwall, hval, hlh2, hgap⟩ := e4_native_wall_exact hR
  have hw := e4_repaired_global_wall_exact
  exact ⟨nkap.trans wkap.symm, wkap, nμ.trans wμ.symm, wμ, hnu, hwall.trans hw.symm, hw,
    (exact_native_e4_value hR).symm, hlh2, hgap⟩

section NumericBelowEps0
open R1Calculator
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
end NumericBelowEps0

#print axioms native_wall_nextEps_all_A
#print axioms native_wall_nextEps_before_BHO
#print axioms nextEps_zetaDeg_zero
#print axioms nextEps_lambdaOp_exact
#print axioms nextEps_repaired_wall_exact
#print axioms nextEps_full_repaired_comparison
#print axioms eps0_full_repaired_comparison
#print axioms e4_repaired_lambda_pair
#print axioms e4_repaired_global_wall_exact
#print axioms e4_native_wall_exact
#print axioms e4_full_repaired_comparison
#print axioms r1calc_omega_endpoint
#print axioms r1calc_omega_interval

end
end LogicUnity.CrossRepo.WilkenBridgeSuccEpsAndE4Walls
