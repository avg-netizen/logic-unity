import LogicUnity.CrossRepo.WilkenBridgeFirstBandNativeWalls
import LogicUnity.CrossRepo.WilkenBridgeFirstBandExactWalls
import LogicUnity.CrossRepo.WilkenBridgeAllEpsBelowGamma0Walls
import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenBands
import LogicUnity.CrossRepo.DotWilkenBridgeFiniteVeblenUpper
import LogicUnity.CrossRepo.RnVeblenOmega
import LogicUnity.CrossRepo.NativeMuFirstLevelChain
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional Veblen-Gap `μ`-Bound Across All `(φ(n+1, 0), φ(n+1, 1))`,
Exact Native Walls on `(φ(2, 0), φ(2, 1))`, and All-Ordinals Agreement Below `φ(2, 1)`

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Unconditional gap `μ`-bound across every finite Veblen level `n ≥ 1` (`Section 1`):**
   - `native_mu_lt_power_between_zero_and_one`: for every `n ≥ 1` and every epsilon ordinal `a`
     with `φ(n + 1, 0) < a < φ(n + 1, 1)`, `muVal R a < ω ^ (n + 1)`.
   - `gap_mu_agreement_below_veblen_one`: for every `n ≥ 1` and every epsilon `β < φ(n + 1, 1)`,
     `muVal R β = ω ^ (n + 1) → β = φ(n + 1, 0)` (in particular `β ∈ Set.range (veblen (n + 1))`),
     discharging the gap `μ`-agreement blocker at `φ(n + 1, 1)` for all `n ≥ 1`.

2. **Exact `κ`/`μ`/`ν` agreement across the entire `(φ(2, 0), φ(2, 1))` gap (`Section 2`):**
   - `second_gap_mu_eq_omega`: for every epsilon `a` with `φ(2, 0) < a < φ(2, 1)`,
     `muVal R a = ω = muBase 1 a`, `kappaVal R a = fixedOps.kappa [] a = a`, and
     `∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ`.

3. **Exact native terminal wall recursion on `(φ(2, 0), φ(2, 1))` and unconditional all-ordinals
   `ExactWall` / `κ`-agreement below `φ(2, 1)` (`Section 3`):**
   - `second_gap_zetaDeg` & `second_gap_repaired_wall_reduction`: for every `ξ` with
     `φ(2, 0) < ξ < φ(2, 1)`, `zetaDeg stdΩ (ε_ ξ) = logend ξ` and
     `(trackingPair [] (ε_ ξ)).total = ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total`.
   - `second_gap_native_wall_exact`: for every `ξ` with `φ(2, 0) < ξ < φ(2, 1)`,
     `lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ)`.
   - `below_phi_two_one_unconditional`: for EVERY ordinal `x < φ(2, 1)` (principal and
     non-principal alike), `kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x`, extending the
     unconditional all-ordinals frontier from `ε_(φ(2, 0) + ω)` to `φ(2, 1)`.
   - `second_gap_full_agreement` & `second_gap_agreement_wilken`: full 5-way agreement
     (`κ`, `μ`, full `ν`, `ExactWall`, `lh2`) at every epsilon `a ∈ (φ(2, 0), φ(2, 1))`.

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 4`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open Alexander313.Carlson (coreBound)
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open RnSerialCalibration (rows2_rows1)
open RnCanonicalValueLimit
open RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open DotWilkenHeight
open RnQ2DirectUpper (unit unit_epsilon_fixed unit_exponential_fixed)
open RnVeblenOmega (ForkPos VTm Cov PatPos val iterVeb val_iterVeb fork_iter_cofinal
  veblen_le_source rowOne_refl)
open RnSharpWilkenLandmarks (forkPos_of_vec)
open DotWilkenBridgeFiniteVeblenUpper (forkBase fork_at_power_block
  native_mu_lt_power_below_forkBase native_mu_le_power_at_forkBase)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open DotWilkenBridgePowerTerminal (terminal_cap_floor)
open DotWilkenBridgeSquareThreshold (lhVal_lt_kappa_mul_base_of_mu_le)
open DotWilkenBridgeFirstVeblenBand (native_mu_eq_omega_below_phi_two)
open DotWilkenBridgeFirstBandTails (first_veblen_lt_gamma first_veblen_lt_answer
  kappa_fixed_below_first_veblen opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgeOmegaTerminal (native_nu_omega_exact terminal_wall_omega_bounds
  native_pair_at_mu_omega)
open DotWilkenBridgeOmegaCopy (omegaTail omega_tail_succ_of_cofinal_copy)
open DotWilkenBridgeBlockFold DotWilkenBridgeCellFold
open DotWilkenBridgeNativeCellFold (in_bar_lower address_grid_dvd positive_residue_rows)
open DotWilkenBridgeNativePairFold (non_initial_row1_same_address_cell)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeFullCommonNu (native_repaired_nu_entire_common_domain)
open NativeMuFirstLevel (nuWidth_zero nuWidth_last_power)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_opow)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local
  isSuccLimit_gamma0_local veblenShift le_veblenShift isVeblenFixAddNat
  theta_std_two_zero_veblen theta_std_two_one_Omega1 gamma0_lt_stdΩ_one)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeFiniteVeblenBands (veblen_lt_forkBase_succ_of_lt finite_band_mu_exact
  wilken_lambda_at_shifted_veblen wilken_lambda_at_succ_shifted_veblen)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact
  all_eps_below_gamma0_bridge)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd logend_lt_of_between_lastSplit
  logend_lt_of_lt_opow lhVal_succ_eq exists_index_lt_unit_of_isEps
  first_band_native_wall_exact below_phi_two_unconditional)
open WilkenBridgeFirstBandExactWalls (phi_two_full_unconditional_agreement)
open WilkenBridgeSuccEpsAndE4Walls (nextEps_full_repaired_comparison)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Unconditional Gap `μ`-Bound on `(φ(n+1, 0), φ(n+1, 1))` for Every `n ≥ 1` -/

private theorem forkBase_lt_gamma_local (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_of_pos_local {γ t : O} (gp : 0 < γ) : IsEps (veblen γ t) :=
  (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt gp t)

private theorem veblen_nat_succ_one_lt_forkBase_succ (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) 1 < forkBase (n + 1) := by
  have h1 : (1 : O) < forkBase (n + 1) :=
    one_lt_of_eps (veblen_isEps_of_pos_local (by exact_mod_cast Nat.succ_pos (n + 1)))
  exact veblen_lt_forkBase_succ_of_lt h1

/-- Explicit `ForkPos R n c b` at `c = nuVal R a (ω^(n+1)) = a * ω^(n+1)` whenever
`a < Γ₀` is an epsilon with `ω^(n+1) ≤ muVal R a`. -/
private theorem forkPos_at_exact_power_block {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (aΓ : a < Γ₀) (ep : IsEps a) (n : ℕ)
    (hge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a) :
    let m : O := ((n + 1 : ℕ) : O)
    let c : O := a * (ω : O) ^ m
    ∃ b : O, ForkPos R n c b ∧ b ≤ lhVal a ∧ R 1 a c := by
  intro m c
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have ka : kappaVal R a = a := hbridge.1.trans hbridge.2.1
  have hsmall : muVal R a < a := hbridge.2.2.2.1
  have mp : (0 : O) < m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have ma : m < a := (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self ep)
  let ξ : O := (ω : O) ^ m
  have hnu : nuVal R a ξ = c := by
    have h := nuVal_power_exact_of_small hR aA ep hsmall mp hge
    rwa [ka] at h
  have hN := nuVal_mem_nuSet hR a1 aA ai hge
  let y (i : Fin (n + 1)) : O := c + a * ((i.val + 1 : ℕ) : O)
  have ap : 0 < a := a1.pos
  have ym (i : Fin (n + 1)) : y i ≤ c + a * m := by
    apply add_le_add_right
    apply mul_le_mul_right
    change ((i.val + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O)
    exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have hBL : ∀ i, y i ∈ blockJBar R a ξ := by
    intro i
    rcases hge.lt_or_eq with nt | e
    · have W := powerCap_below_base hR aA ep ma nt
      have I : powerWidthIdx R a m = m + 1 := mul_left_cancel₀ ap.ne' W
      have endp := nuWidth_endpoint hR aA ep nt
      rw [← powerWidthIdx_mul hR aA ep nt, I, hnu, ka] at endp
      unfold blockJBar
      rw [if_pos nt, hnu, ← endp]
      exact ⟨le_self_add, (ym i).trans_lt ((add_lt_add_iff_left _).2
        ((Ordinal.isNormal_mul_right ap).strictMono (lt_add_one m)))⟩
    · have H := terminal_cap_floor hR aA ep ma e
      unfold terminalCap at H
      have e' : muVal R a = ξ := e.symm
      rw [e, e'] at H
      have L := (chart_adjunction hR aA ep hN.1.2).2 H
      have V : c + a * m ≤ lhVal a := by
        change liftChart R a (nuVal R a ξ) (a * m) ≤ lhVal a at L
        rw [← add_zero (a * m), lift_mul_add ap, kappaVal_zero hR, add_zero, hnu, ka] at L
        exact L
      unfold blockJBar
      rw [if_neg (not_lt_of_ge e.ge), hnu]
      exact ⟨le_self_add, (ym i).trans V⟩
  have h0 : c < y ⟨0, Nat.succ_pos _⟩ := by
    simpa only [y, Fin.val_mk, zero_add, Nat.cast_one, mul_one] using lt_add_of_pos_right c ap
  have hinc : ∀ i : Fin n, y ⟨i.val, by omega⟩ < y ⟨i.val + 1, by omega⟩ := fun i =>
    (add_lt_add_iff_left c).2 ((Ordinal.isNormal_mul_right ap).strictMono
      (by exact_mod_cast (show i.val + 1 < (i.val + 1) + 1 by omega)))
  have hrows : ∀ i, R 2 c (y i) := fun i => by
    rw [← hnu]
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai hge).2
      ⟨hBL i, by rw [ka]; exact dvd_add (dvd_mul_right a ξ) (dvd_mul_right a _)⟩
  have hup : ∀ i, y i ≤ lhVal a := fun i =>
    ((mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ, hge, hBL i⟩).2
  have hF : ForkPos R n c (y ⟨n, Nat.lt_succ_self n⟩) := forkPos_of_vec y h0 hinc hrows
  have h1ac : R 1 a c := by
    have hbase := (kappaVal_spec hR aA).2.1.1
    rw [ka] at hbase
    exact (laws hR).between hbase (Ordinal.le_mul_left a (opow_pos _ omega0_pos)) (hnu ▸ hN.1.2)
  exact ⟨y ⟨n, Nat.lt_succ_self n⟩, hF, hup _, h1ac⟩

/-- **Unconditional gap `μ`-bound across every finite Veblen level `n ≥ 1`**:
for every `n ≥ 1` and every epsilon ordinal `a` with `φ(n + 1, 0) < a < φ(n + 1, 1)`,
`muVal R a < ω ^ (n + 1)`. -/
theorem native_mu_lt_power_between_zero_and_one {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {a : O} (ha_lo : forkBase n < a)
    (ha_hi : a < veblen ((n + 1 : ℕ) : O) 1) (ep : IsEps a) :
    muVal R a < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- Now `n = j + 1`, so `n + 1 = j + 2`.
  let m : O := ((j + 1 + 1 : ℕ) : O)
  have aΓ : a < Γ₀ :=
    (ha_hi.trans (veblen_nat_succ_one_lt_forkBase_succ (j + 1))).trans
      (forkBase_lt_gamma_local (j + 2))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have ap : 0 < a := a1.pos
  have ka : kappaVal R a = a :=
    (all_eps_below_gamma0_bridge hR aΓ ep).1.trans (all_eps_below_gamma0_bridge hR aΓ ep).2.1
  by_contra! hge
  -- Step 1: exact fork `ForkPos R (j + 1) c b` at `c = a * ω ^ (j + 2)` with `R 1 a c`
  obtain ⟨b, hf, _, h1ac⟩ := forkPos_at_exact_power_block hR aΓ ep (j + 1) hge
  let c : O := a * (ω : O) ^ m
  -- Step 2: build a fork strictly inside `(0, a)` from `p := forkBase (j + 1) < a`
  let p : O := forkBase (j + 1)
  have pΓ : p < Γ₀ := forkBase_lt_gamma_local (j + 1)
  have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have pE : IsEps p := veblen_isEps_of_pos_local (by exact_mod_cast Nat.succ_pos (j + 1))
  have hμp : (ω : O) ^ m ≤ muVal R p :=
    native_mu_ge_veblen_below_A hR m (by dsimp only [m]; exact_mod_cast Nat.succ_pos (j + 1)) 0 pA
  obtain ⟨x₀, y₀, hx₀0, hy₀inc, hy₀rows, hy₀up, _⟩ :=
    fork_at_power_block hR pA pE (j + 1) hμp
  have hx₀_pos : 0 < x₀ := by
    have hF₀ := forkPos_of_vec y₀ hx₀0 hy₀inc hy₀rows
    exact (strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hF₀) (ForkPos.rowTwo hF₀)).bot_lt
  have hy₀_lt_a : ∀ i, y₀ i < a := fun i =>
    (hy₀up i).trans_lt ((lhVal_lt_kappaVal_of_lt hR ha_lo aA).trans_eq ka)
  have hx₀_le_y₀ : ∀ i : Fin (j + 1 + 1), x₀ ≤ y₀ i := by
    intro i
    have hmono : ∀ k : ℕ, (hk : k < j + 1 + 1) → x₀ < y₀ ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact hx₀0
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (hy₀inc ⟨k, by omega⟩)
    exact (hmono i.val i.isLt).le
  -- Step 3: `sb := .veb (j + 2) .nil (.veb 0 .nil .nil)` has `val sb = forkBase (j + 1) + 1`
  -- and is cofinally covered below `c` (by `smallInterval_recurrence`) and hence below `b`
  let sb : VTm := .veb (j + 1 + 1) .nil (.veb 0 .nil .nil)
  have hsb_val : val sb = forkBase (j + 1) + 1 := by
    simp [sb, val, forkBase, veblen_zero_apply]
  have hωm_lim : IsSuccLimit ((ω : O) ^ m) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (by dsimp only [m]; exact_mod_cast (Nat.succ_pos (j + 1)).ne')
  have hsb_c : ∀ w < c, ∃ z < c, Cov R sb w z := by
    intro w hw
    let q : O := w / a + 1
    have hw_lt_aq : w < a * q :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').2 (lt_add_one (w / a))
    have hdiv_lt : w / a < (ω : O) ^ m :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').1 hw
    have hq_lt : q < (ω : O) ^ m := hωm_lim.add_one_lt hdiv_lt
    have hq1_lt : q + 1 < (ω : O) ^ m := hωm_lim.add_one_lt hq_lt
    let x' : O := a * q + x₀
    let y' (i : Fin (j + 1 + 1)) : O := a * q + y₀ i
    have h0' : x' < y' ⟨0, Nat.succ_pos _⟩ := (add_lt_add_iff_left _).2 hx₀0
    have hinc' : ∀ i : Fin (j + 1), y' ⟨i.val, by omega⟩ < y' ⟨i.val + 1, by omega⟩ := fun i =>
      (add_lt_add_iff_left _).2 (hy₀inc i)
    have hrows' : ∀ i, R 2 x' (y' i) := fun i => by
      have h := (smallInterval_recurrence hR a1 aA ai q x₀ (y₀ i) hx₀_pos
        (hx₀_le_y₀ i) ((hy₀_lt_a i).le.trans_eq ka.symm)).2.2 (hy₀rows i)
      simpa only [x', y', ka] using h
    have hF' : ForkPos R (j + 1) x' (y' ⟨j + 1, Nat.lt_succ_self _⟩) :=
      forkPos_of_vec y' h0' hinc' hrows'
    let b' : O := y' ⟨j + 1, Nat.lt_succ_self _⟩
    have hb'_lt_next : b' + 1 < a * (q + 1) := by
      have ha_lim : IsSuccLimit a := NativeMuFirstLevel.eps_limit ep ap
      have hy_succ : y₀ ⟨j + 1, Nat.lt_succ_self _⟩ + 1 < a := ha_lim.add_one_lt (hy₀_lt_a _)
      rw [mul_add_one]
      change a * q + y₀ ⟨j + 1, Nat.lt_succ_self _⟩ + 1 < a * q + a
      rw [add_assoc]
      exact (add_lt_add_iff_left _).2 hy_succ
    have hz_lt_c : b' + 1 < c :=
      hb'_lt_next.trans ((Ordinal.isNormal_mul_right ap).strictMono hq1_lt)
    have hwx' : w < x' := hw_lt_aq.trans (lt_add_of_pos_right _ hx₀_pos)
    have h1xb' : R 1 x' b' := rows2_rows1 hR (ForkPos.rowTwo hF')
    have hC1 : Cov R (.veb 0 .nil .nil) b' (b' + 1) :=
      ⟨b' + 1, ⟨b' + 1, lt_add_one b', le_rfl, rowOne_refl hR _⟩, le_rfl⟩
    exact ⟨b' + 1, hz_lt_c, b', ⟨x', hwx', ⟨⟨b', hF', le_rfl⟩, h1xb'⟩⟩, hC1⟩
  have hsb_b : ∀ w < b, ∃ z < b, Cov R sb w z :=
    (Cov.ex sb).lift hR (ForkPos.rowTwo hf) hsb_c
  -- Step 4: iterate via `fork_iter_cofinal`, reflect from `c` down to `a`, and read off `veblen_le_source`
  have hiter := fork_iter_cofinal hR hf ⟨hsb_c, hsb_b⟩
  have hbound : ∀ k : ℕ, (veblen ((j + 1 : ℕ) : O))^[k] (forkBase (j + 1) + 1) ≤ a := by
    intro k
    cases k with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact (NativeMuFirstLevel.eps_limit ep ap).add_one_lt ha_lo |>.le
    | succ k =>
      have h0c : (0 : O) < c := ap.trans_le (Ordinal.le_mul_left a (opow_pos _ omega0_pos))
      obtain ⟨z, hza, hCz⟩ :=
        (Cov.ex (iterVeb (j + 1) sb (k + 1))).reflect hR h1ac ap ((hiter (k + 1)).1 0 h0c)
      -- `iterVeb (j + 1) sb (k + 1) = .veb (j + 1) (iterVeb (j + 1) sb k) .nil`
      rcases hCz with ⟨e, ⟨x, _, hPat⟩, hez⟩
      have hle : veblen ((j : O) + 1) (val (iterVeb (j + 1) sb k)) ≤ x :=
        veblen_le_source hR hPat
      have hx_lt_a : x < a := (PatPos.lt hPat).trans_le (hez.trans hza.le) |>.trans_le le_rfl
      -- Better: `(PatPos.lt hPat).trans_le hez |>.trans hza`
      have hx_lt_a' : x < a := ((PatPos.lt hPat).trans_le hez).trans hza
      rw [val_iterVeb, hsb_val] at hle
      have hcast : ((j : O) + 1) = ((j + 1 : ℕ) : O) := by simp [Nat.cast_succ]
      rw [hcast, ← Function.iterate_succ_apply' (veblen ((j + 1 : ℕ) : O))] at hle
      exact hle.trans hx_lt_a'.le
  -- Step 5: take supremum over `k : ℕ` to get `veblen (j + 2) 1 ≤ a`, contradicting `ha_hi`
  have hv1_le : veblen ((j + 1 + 1 : ℕ) : O) 1 ≤ a := by
    have hcast : ((j + 1 + 1 : ℕ) : O) = ((j + 1 : ℕ) : O) + 1 := by simp [Nat.cast_succ]
    rw [hcast, veblen_add_one, show (1 : O) = Order.succ 0 by simp, deriv_succ]
    refine Ordinal.nfp_le_iff.2 fun k => ?_
    have h0 : deriv (veblen ((j + 1 : ℕ) : O)) 0 = forkBase (j + 1) := by
      rw [← veblen_add_one, ← hcast]; rfl
    rw [h0, Order.succ_eq_add_one]
    exact hbound k
  exact ha_hi.not_ge hv1_le

/-- **Gap `μ`-agreement below `φ(n + 1, 1)` for EVERY `n ≥ 1`**:
unconditionally in pure `R₂`, the ONLY epsilon ordinal `β < φ(n + 1, 1)` with
`muVal R β = ω ^ (n + 1)` is `β = φ(n + 1, 0)` (hence `β ∈ Set.range (veblen (n + 1))`). -/
theorem gap_mu_agreement_below_veblen_one {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {β : O} (hβ : β < veblen ((n + 1 : ℕ) : O) 1)
    (ep : IsEps β) (hμ : muVal R β = (ω : O) ^ ((n + 1 : ℕ) : O)) :
    β = forkBase n ∧ β ∈ Set.range (veblen ((n + 1 : ℕ) : O)) := by
  rcases lt_trichotomy β (forkBase n) with hlt | rfl | hgt
  · exact absurd hμ (native_mu_lt_power_below_forkBase hR ep n hlt).ne
  · exact ⟨rfl, ⟨0, rfl⟩⟩
  · exact absurd hμ (native_mu_lt_power_between_zero_and_one hR n hn hgt hβ ep).ne

/-! ### Section 2: Exact `κ`/`μ`/`ν` Agreement Across `(φ(2, 0), φ(2, 1))` -/

/-- The second `φ(2, ·)`-fixed point `φ(2, 1)`. -/
noncomputable def phi21 : O := veblen 2 1

theorem unit_lt_phi21 : unit < phi21 :=
  veblen_right_strictMono 2 zero_lt_one

theorem phi21_lt_gamma0 : phi21 < Γ₀ :=
  (veblen_nat_succ_one_lt_forkBase_succ 1).trans (forkBase_lt_gamma_local 2)

theorem phi21_lt_answer : phi21 < A :=
  phi21_lt_gamma0.trans RnGammaZero.gamma0_lt_canonicalAnswer

theorem phi21_epsilon_fixed : ε_ phi21 = phi21 := by
  change veblen 1 (veblen 2 1) = veblen 2 1
  exact veblen_veblen_of_lt one_lt_two 1

theorem phi21_isEps : IsEps phi21 :=
  veblen_isEps_of_pos_local zero_lt_two

/-- **Exact `κ`/`μ`/`ν` agreement on `(φ(2, 0), φ(2, 1))`**:
for every epsilon ordinal `a` strictly between `φ(2, 0)` and `φ(2, 1)`,
`kappaVal R a = fixedOps.kappa [] a = a`, `muVal R a = ω = muBase 1 a`, and
`∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ`. -/
theorem second_gap_mu_eq_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (hlo : unit < a) (hhi : a < phi21) (ep : IsEps a) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = ω ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ) := by
  have aΓ : a < Γ₀ := hhi.trans phi21_lt_gamma0
  have aA : a < A := hhi.trans phi21_lt_answer
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have hμ_ge : (ω : O) ≤ muVal R a := omega0_le_muVal hR aA ep
  have hμ_lt : muVal R a < (ω : O) ^ (2 : O) := by
    have h := native_mu_lt_power_between_zero_and_one hR 1 le_rfl hlo hhi ep
    simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using h
  obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA ep
  have hη_ge : (1 : O) ≤ η := Order.one_le_iff_pos.2 ηp
  have hη_lt : η < 2 := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_lt)
  have hη_eq : η = 1 := le_antisymm
    (Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using hη_lt)) hη_ge
  have hμ_eq : muVal R a = ω := by rw [hη, hη_eq, opow_one]
  have hμW_le : muBase 1 a ≤ ω := hμ_eq ▸ hbridge.2.2.1
  have hμW_ge : (ω : O) ≤ muBase 1 a := by
    obtain ⟨γ, _, gp, _, _, hμW, _, _⟩ :=
      WilkenBridgeAllEpsBelowGamma0Walls.all_eps_below_gamma0_repaired_global_wall aΓ ep
    rw [hμW]
    simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 gp)
  have hμW_eq : muBase 1 a = ω := le_antisymm hμW_le hμW_ge
  refine ⟨hbridge.1, hbridge.2.1, hμ_eq, hμ_eq.trans hμW_eq.symm, ?_⟩
  intro ξ hξ
  exact hbridge.2.2.2.2.1 ξ (hμW_eq.symm ▸ hξ)

/-! ### Section 3: Exact Native & Repaired Walls on `(φ(2, 0), φ(2, 1))` and All-Ordinals Agreement Below `φ(2, 1)` -/

private theorem gamma0_lt_towerID_one_local : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem phi21_lt_towerID_one : phi21 < towerID 1 :=
  phi21_lt_gamma0.trans gamma0_lt_towerID_one_local

private theorem eps_between_unit_phi21 {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    unit < ε_ ξ ∧ ε_ ξ < phi21 :=
  ⟨unit_epsilon_fixed ▸ veblen_right_strictMono 1 hlo,
   phi21_epsilon_fixed ▸ veblen_right_strictMono 1 hhi⟩

private theorem lt_eps_of_between_unit_phi21 {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    ξ < ε_ ξ := by
  have hle : ξ ≤ ε_ ξ := by
    have h := (isNormal_veblen 1).strictMono.id_le ξ
    rwa [HeightThetaGammaZero.veblen_one_eq_epsilon] at h
  refine hle.lt_of_ne fun heq => ?_
  have hmem : ξ ∈ Set.range (deriv (veblen 1)) := by
    rw [mem_range_deriv (isNormal_veblen 1), HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact heq.symm
  obtain ⟨δ, hδ⟩ := hmem
  have hveb2 : veblen 2 δ = ξ := by
    rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]
    exact hδ
  have hδp : 0 < δ := by
    rw [← hveb2] at hlo
    exact (veblen_right_strictMono 2).lt_iff_lt.1 hlo
  have hphi_le : phi21 ≤ ξ := by
    rw [← hveb2]
    exact (veblen_right_strictMono 2).monotone (Order.one_le_iff_pos.2 hδp)
  exact hhi.not_ge hphi_le

/-- Every epsilon ordinal strictly between `φ(2, 0)` and `φ(2, 1)` is `ε_ ξ` for a unique
`ξ` strictly between `φ(2, 0)` and `φ(2, 1)`. -/
theorem exists_index_between_unit_phi21 {a : O} (hlo : unit < a) (hhi : a < phi21) (ep : IsEps a) :
    ∃ ξ : O, unit < ξ ∧ ξ < phi21 ∧ ε_ ξ = a := by
  have hm : a ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    have eb : b = 0 := Order.lt_one_iff.mp hb
    subst b
    simpa [veblen_zero] using (show (ω : O) ^ a = a from ep)
  obtain ⟨ξ, hξ⟩ := hm
  rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hξ
  have hξlo : unit < ξ := by
    rw [← unit_epsilon_fixed, ← hξ] at hlo
    exact (veblen_right_strictMono 1).lt_iff_lt.1 hlo
  have hξhi : ξ < phi21 := by
    rw [← phi21_epsilon_fixed, ← hξ] at hhi
    exact (veblen_right_strictMono 1).lt_iff_lt.1 hhi
  exact ⟨ξ, hξlo, hξhi, hξ⟩

private theorem eps_succ_eq_nextEps_local (γ : O) : ε_ (γ + 1) = nextEps (ε_ γ) := by
  apply le_antisymm
  · have hlt : ε_ γ < nextEps (ε_ γ) := lt_nextEps (ε_ γ)
    have hmem : nextEps (ε_ γ) ∈ Set.range (veblen 1) := by
      rw [mem_range_veblen one_ne_zero]
      intro b hb
      have eb : b = 0 := Order.lt_one_iff.mp hb
      subst b
      simpa [veblen_zero] using nextEps_isEps (ε_ γ)
    obtain ⟨ζ, hζ⟩ := hmem
    rw [HeightThetaGammaZero.veblen_one_eq_epsilon] at hζ
    have hγζ : γ < ζ := by
      rw [← hζ] at hlt
      exact (veblen_right_strictMono 1).lt_iff_lt.1 hlt
    rw [← hζ]
    exact (veblen_right_strictMono 1).monotone (Order.add_one_le_of_lt hγζ)
  · exact nextEps_le_of_lt_eps
      ((veblen_right_strictMono 1) (lt_add_one γ)) (omega0_opow_epsilon _)

/-- Exact `veblenShift 1` inverse on `(φ(2, 0), φ(2, 1))`, plus `zetaDeg` and repaired-Wilken
global wall reduction: for every `ξ` with `φ(2, 0) < ξ < φ(2, 1)`,
`zetaDeg stdΩ (ε_ ξ) = logend ξ` and
`(trackingPair [] (ε_ ξ)).total = ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total`. -/
theorem second_gap_repaired_wall_reduction {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    zetaDeg stdΩ (ε_ ξ) = logend ξ ∧
    (trackingPair [] (ε_ ξ)).total =
      ε_ ξ * (ω + 1) + (trackingPair [] (logend ξ)).total := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
  have eaΓ : ε_ ξ < Γ₀ := ea_hi.trans phi21_lt_gamma0
  have h1Γ : (1 : O) < Γ₀ := (by exact_mod_cast natCast_lt_omega0 1 : (1 : O) < ω).trans omega0_lt_gamma0_local
  have hlast1 : lastExp (1 : O) = 0 := by
    simpa only [opow_zero] using lastExp_opow (0 : O)
  have hzero_tot : (trackingPair [] 0).total = 0 := by
    have h := WilkenLocation.zero_wall
    unfold ExactWall at h
    rw [lhVal_zero] at h
    exact h.symm
  -- Find `t` with `veblenShift 1 t = ξ`
  have ht_ex : ∃ t : O, veblenShift 1 t = ξ ∧
      (∀ k : ℕ, ξ = unit + ((k + 1 : ℕ) : O) → t = unit + (k : O)) ∧
      (unit + ω ≤ ξ → t = ξ) := by
    by_cases hfin : ξ < unit + ω
    · have hdiff : ξ - unit < ω := by
        have hsum : unit + (ξ - unit) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left unit).1 (hsum.symm ▸ hfin)
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : unit + (m : O) = ξ := by rw [← hm, Ordinal.add_sub_cancel_of_le hlo.le]
      cases m with
      | zero => exact absurd (by simpa using hsum) hlo.ne
      | succ k =>
        refine ⟨unit + (k : O), ?_, ?_, ?_⟩
        · have hfix : isVeblenFixAddNat 1 (unit + (k : O)) :=
            ⟨unit, unit_epsilon_fixed, k, rfl⟩
          unfold veblenShift
          rw [if_pos hfix, ← hsum, Nat.cast_succ, add_assoc]
        · intro k' hk'
          have hkk' : ((k + 1 : ℕ) : O) = ((k' + 1 : ℕ) : O) := by
            have := (add_left_cancel (hsum.trans hk'))
            exact this
          have : k = k' := by
            have : k + 1 = k' + 1 := Nat.cast_injective hkk'
            omega
          rw [this]
        · intro hge; exact absurd (hfin.trans_le hge) (lt_irrefl _)
    · push Not at hfin
      have hnofix : ¬ isVeblenFixAddNat 1 ξ := by
        rintro ⟨f, hf, k, hfk⟩
        have hmem : f ∈ Set.range (deriv (veblen 1)) := by
          rw [mem_range_deriv (isNormal_veblen 1)]; exact hf
        obtain ⟨δ, hδ⟩ := hmem
        have hveb2 : veblen 2 δ = f := by
          rw [show (2 : O) = 1 + 1 by norm_num, veblen_add_one]; exact hδ
        rcases eq_zero_or_pos δ with rfl | hδp
        · have hfu : f = unit := hveb2.symm
          rw [hfu] at hfk
          have hlt : ξ < unit + ω := hfk ▸ (add_lt_add_iff_left unit).2 (natCast_lt_omega0 k)
          exact hlt.not_ge hfin
        · have hphi_le : phi21 ≤ f := hveb2 ▸ (veblen_right_strictMono 2).monotone (Order.one_le_iff_pos.2 hδp)
          exact hhi.not_ge (hphi_le.trans (hfk ▸ le_self_add))
      refine ⟨ξ, ?_, ?_, fun _ => rfl⟩
      · unfold veblenShift; rw [if_neg hnofix]
      · intro k hk
        have hlt : ξ < unit + ω := hk ▸ (add_lt_add_iff_left unit).2 (natCast_lt_omega0 (k + 1))
        exact absurd (hlt.trans_le hfin) (lt_irrefl _)
  obtain ⟨t, ht_sh, ht_fin, ht_inf⟩ := ht_ex
  have ha_eq : veblen 1 (veblenShift 1 t) = ε_ ξ := by
    rw [ht_sh, HeightThetaGammaZero.veblen_one_eq_epsilon]
  have heg : veblen 1 (veblenShift 1 t) < Γ₀ := ha_eq.symm ▸ eaΓ
  -- Compute `zetaDeg stdΩ (ε_ ξ) = logend ξ`
  have hzeta : zetaDeg stdΩ (ε_ ξ) = logend ξ := by
    obtain ⟨_, _, hD, hE, _⟩ := wilken_lambda_at_shifted_veblen zero_lt_one h1Γ heg
    rw [ha_eq] at hD hE
    by_cases hfin : ξ < unit + ω
    · have hdiff : ξ - unit < ω := by
        have hsum : unit + (ξ - unit) = ξ := Ordinal.add_sub_cancel_of_le hlo.le
        exact (add_lt_add_iff_left unit).1 (hsum.symm ▸ hfin)
      obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hdiff
      have hsum : unit + (m : O) = ξ := by rw [← hm, Ordinal.add_sub_cancel_of_le hlo.le]
      cases m with
      | zero => exact absurd (by simpa using hsum) hlo.ne
      | succ k =>
        have hlog0 : logend ξ = 0 := by
          rw [← hsum, Nat.cast_succ, ← add_assoc]
          exact logend_add_one _
        rw [hlog0]
        have htk : t = unit + (k : O) := ht_fin k hsum.symm
        cases k with
        | zero =>
          have ht_unit : t = unit := by simpa using htk
          change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
            logend (argE stdΩ (ε_ ξ))) = 0
          rw [hD, mul_one, hE, ht_unit]
          have hsup : IsSupPt stdΩ (stdΩ 1) unit := by
            intro j hj
            rw [DotWilkenBridgeWilkenFirstBand.theta_first_veblen_band j hj]
            exact (((veblen_right_strictMono 1) hj).trans_eq unit_epsilon_fixed).le
          rw [if_pos hsup]
        | succ k' =>
          have ht_succ : t = (unit + (k' : O)) + 1 := by
            rw [htk, Nat.cast_succ, add_assoc]
          have h1 := (wilken_lambda_at_succ_shifted_veblen zero_lt_one h1Γ
            (ht_succ ▸ heg)).1
          rw [← ht_succ, ha_eq] at h1
          exact h1
    · push Not at hfin
      have ht_eq : t = ξ := ht_inf hfin
      change (if IsSupPt stdΩ (argD stdΩ (ε_ ξ)) (argE stdΩ (ε_ ξ)) then 0 else
        logend (argE stdΩ (ε_ ξ))) = logend ξ
      rw [hD, mul_one, hE, ht_eq]
      rcases Ordinal.zero_or_succ_or_isSuccLimit ξ with rfl | ⟨γ, rfl⟩ | hξlim
      · exact absurd hlo (not_lt_of_ge zero_le)
      · rw [Order.succ_eq_add_one, logend_add_one γ]
        split_ifs <;> rfl
      · have hnsup : ¬ IsSupPt stdΩ (stdΩ 1) ξ := by
          intro hsup
          have hle_j : ∀ j < ξ, ε_ j ≤ ξ := by
            intro j hj
            have hjΓ : j < Γ₀ := hj.trans (hhi.trans phi21_lt_gamma0)
            have L := stdLadder
            have sq : bigTheta stdΩ 2 2 1 = stdΩ 1 * stdΩ 1 := by
              rw [bigTheta_top (Ω := stdΩ) (n := 2) (k := 2) (j := 1) (by omega)]
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              rw [theta_zero (by omega) L, theta_std_two_one_Omega1]
            have h1_lt : (1 : O) < stdΩ 1 := L.one_lt 0
            have hjΩ : j < stdΩ 1 := hjΓ.trans gamma0_lt_stdΩ_one
            have hd2 : stdΩ 1 * 1 + j < thetaSup stdΩ 2 1 := by
              rw [mul_one]
              have h2 : stdΩ 1 + j < stdΩ 1 * 2 := by
                rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 hjΩ
              have h3 : stdΩ 1 * 2 < stdΩ 1 * stdΩ 1 :=
                (Ordinal.isNormal_mul_right (L.pos 1)).strictMono
                  ((natCast_lt_omega0 2).trans ((opow_one (ω : O)).symm.trans_lt
                    ((Ordinal.isNormal_opow one_lt_omega0).strictMono h1_lt |>.trans_eq
                      (Wilken2021W22Witness.omega_hi_eps L 0))))
              exact (h2.trans h3).trans (sq ▸ lt_thetaSup (n := 2) (j := 1) L (by decide) 2)
            have hth : thetaLim stdΩ 0 (stdΩ 1 + j) = veblen 1 (veblenShift 1 j) := by
              have h1 := thetaLim_eq L (by decide) hd2
              rw [mul_one] at h1
              rw [h1]
              have h2 := theta_std_two_zero_veblen 1 h1Γ j hjΩ
              simpa only [mul_one] using h2
            have hstep : ε_ j ≤ thetaLim stdΩ 0 (stdΩ 1 + j) := by
              rw [hth, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
              exact (veblen_right_strictMono 1).monotone (le_veblenShift 1 j)
            exact hstep.trans (hsup j hj)
          have hε_le : ε_ ξ ≤ ξ := by
            change veblen 1 ξ ≤ ξ
            rw [(isNormal_veblen 1).apply_of_isSuccLimit hξlim]
            exact Ordinal.iSup_le fun j => hle_j j.1 j.2
          exact (lt_eps_of_between_unit_phi21 hlo hhi).not_ge hε_le
        rw [if_neg hnsup]
  refine ⟨hzeta, ?_⟩
  have hwall := shifted_veblen_repaired_global_wall_exact zero_lt_one h1Γ heg
  dsimp only at hwall
  rw [ha_eq, opow_one, mul_one, hlast1, hzero_tot, add_zero, hzeta, ← mul_add_one] at hwall
  exact hwall

private theorem dvd_pos_le_local {w η : O} (hη : 0 < η) (hd : w ∣ η) : w ≤ η := by
  obtain ⟨q, hq⟩ := hd
  have hqp : 0 < q := by
    by_contra! hq0
    rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
    exact hη.ne' hq
  exact hq ▸ Ordinal.le_mul_left w hqp

/-- **Uniform native terminal wall lower bound on `(φ(2, 0), φ(2, 1))` by index divisibility**:
for every `j < φ(2, 1)` and every `ξ` with `φ(2, 0) < ξ < φ(2, 1)` and `ω ^ j ∣ ξ`,
`omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ)`. -/
theorem second_gap_native_wall_lower_of_dvd {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ j < phi21, ∀ ξ : O, unit < ξ → ξ < phi21 → (ω : O) ^ j ∣ ξ →
      omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ ξ hlo hhi _
    have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans phi21_lt_answer
    have μa : muVal R (ε_ ξ) = ω := (second_gap_mu_eq_omega hR ea_lo ea_hi ep).2.2.1
    simpa only [omegaTail, lhVal_zero, add_zero] using
      (terminal_wall_omega_bounds hR aa ep μa).1
  | add_one j ih =>
    intro hj1 ξ hlo hhi hdvd
    have hj : j < phi21 := (lt_add_one j).trans hj1
    have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans phi21_lt_answer
    have hsec := second_gap_mu_eq_omega hR ea_lo ea_hi ep
    have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
    have hξp : 0 < ξ := (one_lt_of_eps unit_exponential_fixed).pos.trans hlo
    have hdvd_j : (ω : O) ^ j ∣ ξ := dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd
    have reach : omegaTail R (ε_ ξ) (lhVal j) ≤ lhVal (ε_ ξ) := ih hj ξ hlo hhi hdvd_j
    have j_lt_ξ : j < ξ :=
      (lt_add_one j).trans_le ((right_le_opow (j + 1) one_lt_omega0).trans (dvd_pos_le_local hξp hdvd))
    have j_lt_a : j < ε_ ξ := j_lt_ξ.trans (lt_eps_of_between_unit_phi21 hlo hhi)
    have lhj_lt_k : lhVal j < kappaVal R (ε_ ξ) := lhVal_lt_kappaVal_of_lt hR j_lt_a aa
    have hξ_lim : IsSuccLimit ξ := by
      have hω_dvd : (ω : O) ∣ ξ := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact hξp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have cof : ∀ z < ε_ ξ, ∃ β, z < β ∧ β < ε_ ξ ∧ (ω : O) ^ β = β ∧ muVal R β = ω ∧
        omegaTail R β (lhVal j) ≤ lhVal β := by
      intro z hz
      have hsup : ε_ ξ = ⨆ δ : Set.Iio ξ, ε_ δ.1 := by
        simpa only [HeightThetaGammaZero.veblen_one_eq_epsilon] using
          (isNormal_veblen 1).apply_of_isSuccLimit hξ_lim
      rw [hsup] at hz
      obtain ⟨⟨δ, hδξ⟩, hzδ⟩ := (Ordinal.lt_iSup_iff).1 hz
      let δ' : O := max δ unit
      have hδ'_lt : δ' < ξ := max_lt hδξ hlo
      obtain ⟨γ, hδ'γ, hγξ, hγdvd⟩ := cofinal_opow_dvd hξp hdvd δ' hδ'_lt
      have hγlo : unit < γ := (le_max_right δ unit).trans_lt hδ'γ
      have hγhi : γ < phi21 := hγξ.trans hhi
      have ⟨eγ_lo, eγ_hi⟩ := eps_between_unit_phi21 hγlo hγhi
      have epγ : IsEps (ε_ γ) := omega0_opow_epsilon _
      have hδγ : δ < γ := (le_max_left δ unit).trans_lt hδ'γ
      refine ⟨ε_ γ, hzδ.trans ((veblen_right_strictMono 1) hδγ),
        (veblen_right_strictMono 1) hγξ, epγ,
        (second_gap_mu_eq_omega hR eγ_lo eγ_hi epγ).2.2.1, ih hj γ hγlo hγhi hγdvd⟩
    have bc : omegaTail R (ε_ ξ) (lhVal j) + 1 < coreBound :=
      (HeightCoreThetaDichotomy.coreBound_isSuccLimit).add_one_lt
        (reach.trans_lt (lhVal_lt_coreBound aa))
    have hR1 : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (lhVal j) + 1) :=
      omega_tail_succ_of_cofinal_copy hR aa ep μa lhj_lt_k reach cof bc
    have hle : omegaTail R (ε_ ξ) (lhVal j) + 1 ≤ lhVal (ε_ ξ) :=
      (kappaVal_spec hR aa).2.1.2 hR1
    rw [lhVal_succ_eq hR (hj1.trans phi21_lt_answer)]
    simpa only [omegaTail, add_assoc] using hle
  | limit j hjlim ih =>
    intro hjhi ξ hlo hhi hdvd
    have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans phi21_lt_answer
    have jA : j < A := hjhi.trans phi21_lt_answer
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hξp : 0 < ξ := (one_lt_of_eps unit_exponential_fixed).pos.trans hlo
    have j_le_ξ : j ≤ ξ :=
      (right_le_opow j one_lt_omega0).trans (dvd_pos_le_local hξp hdvd)
    have j_lt_a : j < ε_ ξ := j_le_ξ.trans_lt (lt_eps_of_between_unit_phi21 hlo hhi)
    have hreach_k : omegaTail R (ε_ ξ) (kappaVal R j) ≤ lhVal (ε_ ξ) := by
      by_contra! hlt
      have hbase : kappaVal R (ε_ ξ) * (ω + 1) ≤ lhVal (ε_ ξ) :=
        (terminal_wall_omega_bounds hR aa ep
          (second_gap_mu_eq_omega hR ea_lo ea_hi ep).2.2.1).1
      let y := lhVal (ε_ ξ) - kappaVal R (ε_ ξ) * (ω + 1)
      have hxy : kappaVal R (ε_ ξ) * (ω + 1) + y = lhVal (ε_ ξ) :=
        Ordinal.add_sub_cancel_of_le hbase
      have hy_lt : y < kappaVal R j := by
        rw [omegaTail] at hlt
        exact (add_lt_add_iff_left _).1 (hxy.trans_lt hlt)
      have ht : kIndex y < j := (lt_kappaVal_iff_kIndex_lt hR jA).1 hy_lt
      have ht1 : kIndex y + 1 < j := hjlim.add_one_lt ht
      have hmem := (kIndex_eq_iff_mem_compI hR (ht.trans jA)).1 rfl
      have hy_lt_succ : y < lhVal (kIndex y + 1) := by
        rw [lhVal_succ_eq hR (ht1.trans jA)]
        exact Order.lt_add_one_iff.2 hmem.2
      have htdvd : (ω : O) ^ (kIndex y + 1) ∣ ξ := dvd_trans (opow_dvd_opow_of_le ht1.le) hdvd
      have hstep := ih (kIndex y + 1) ht1 (ht1.trans hjhi) ξ hlo hhi htdvd
      exact lt_irrefl _ ((hxy.symm ▸ (add_lt_add_iff_left _).2 hy_lt_succ).trans_le hstep)
    have hkj_pos : 0 < kappaVal R j := hjlim.pos.trans_le (le_kappaVal hR jA)
    have hkj_le_lhj : kappaVal R j ≤ lhVal j := kappaVal_le_lhVal hR jA
    have hlhj_le_ka : lhVal j ≤ kappaVal R (ε_ ξ) :=
      (lhVal_lt_kappaVal_of_lt hR j_lt_a aa).le
    have hRj : R 1 (kappaVal R j) (lhVal j) := (kappaVal_spec hR jA).2.1.1
    have hRlift : R 1 (omegaTail R (ε_ ξ) (kappaVal R j)) (omegaTail R (ε_ ξ) (lhVal j)) :=
      (smallInterval_recurrence hR a1 aa ai (ω + 1) (kappaVal R j) (lhVal j)
        hkj_pos hkj_le_lhj hlhj_le_ka).1.2 hRj
    have hka_le_w : kappaVal R (ε_ ξ) ≤ omegaTail R (ε_ ξ) (kappaVal R j) :=
      (Ordinal.le_mul_left _ (omega0_pos.trans (lt_add_one _))).trans le_self_add
    have hRbase : R 1 (kappaVal R (ε_ ξ)) (omegaTail R (ε_ ξ) (kappaVal R j)) :=
      (laws hR).between (kappaVal_spec hR aa).2.1.1 hka_le_w hreach_k
    exact (kappaVal_spec hR aa).2.1.2 ((laws hR).trans hRbase hRlift)

/-- **Uniform native terminal wall lower bound on `(φ(2, 0), φ(2, 1))`**:
for every `ξ` with `φ(2, 0) < ξ < φ(2, 1)`, `ε_ ξ * (ω + 1) + lhVal (logend ξ) ≤ lhVal (ε_ ξ)`. -/
theorem second_gap_native_wall_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    ε_ ξ * (ω + 1) + lhVal (logend ξ) ≤ lhVal (ε_ ξ) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have hsec := second_gap_mu_eq_omega hR ea_lo ea_hi ep
  have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
  have hξ0 : ξ ≠ 0 := ((one_lt_of_eps unit_exponential_fixed).pos.trans hlo).ne'
  have hstep := second_gap_native_wall_lower_of_dvd hR (logend ξ)
    ((logend_le_self ξ).trans_lt hhi) ξ hlo hhi (opow_logend_dvd hξ0)
  simpa only [omegaTail, ka] using hstep

/-- Canonical positive-seed rank with explicit `p ≤ m` bound on every seed element. -/
private theorem canonical_positive_seed_rank_le_local {R : Rows} (hR : presents (· ≤ 2) false R)
    {m : O} (hm : m ∈ canonicalRange 2) :
    ∃ Y : Finset O, (∀ p ∈ Y, 0 < p ∧ p ≤ m) ∧
      ∀ f : O → O, SeedMap R Y f → (∀ p ∈ Y, 0 < f p) →
        ∀ t : O, (∀ p ∈ Y, f p ≤ t) → m ≤ t := by
  obtain ⟨c, hV, hE⟩ := hm
  have hW : valueIs R 2 c m := by
    rw [← hE, ← codeValue_eq_canonical hR hV]
    exact codeValue_valueIs hR hV
  obtain ⟨⟨g, hg, h1, h2⟩, hMin⟩ := hW
  let Y := (Finset.univ.image g).filter (fun x => 0 < x)
  have hgm (i : Fin (size c)) : g i ≤ m := h2 ⟨i, rfl⟩
  have hmem (i : Fin (size c)) (hp : 0 < g i) : g i ∈ Y :=
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hp⟩
  refine ⟨Y, ?_, ?_⟩
  · intro p hp
    obtain ⟨hI, hpos⟩ := Finset.mem_filter.1 hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨hpos, hgm i⟩
  · intro f hF hf0 t hft
    let g' : Fin (size c) → O := fun i => if g i = 0 then 0 else f (g i)
    have rels : ∀ i j : Fin (size c), ∀ k ≤ 2, R k (g i) (g j) → R k (g' i) (g' j) := by
      intro i j k hk H
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have lij := (hR.1 _ _).1 H
        apply (hR.1 _ _).2
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · simp only [g', if_pos iz, zero_le]
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact (hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt).le
        · simp [g', Oeq]
      · have lij := (laws hR).le H
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B H)).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact (laws hR).refl _
      · have lij := (laws hR).le (rows2_rows1 hR H)
        rcases lij.lt_or_eq with Olt | Oeq
        · by_cases iz : g i = 0
          · have J : 0 < A := RnCarlsonRecurrence.nat_lt_canonicalAnswer_two 0
            have B := (kappaVal_spec hR J).2.1.2
            rw [kappaVal_zero hR, lhVal_zero] at B
            rw [iz] at H Olt
            exact (Olt.not_ge (B (rows2_rows1 hR H))).elim
          · have ip : 0 < g i := pos_iff_ne_zero.2 iz
            simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
            exact hF.2.2 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt H
        · have I : g' i = g' j := by simp [g', Oeq]
          rw [I]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    have hS : StrictMono g' := by
      intro i j hij
      have Olt := hg.1 hij
      by_cases iz : g i = 0
      · have jp : 0 < g j := iz ▸ Olt
        simp only [g', if_pos iz, if_neg jp.ne']
        exact hf0 _ (hmem j jp)
      · have ip : 0 < g i := pos_iff_ne_zero.2 iz
        simp only [g', if_neg iz, if_neg (ip.trans Olt).ne']
        exact hF.1 _ (hmem i ip) _ (hmem j (ip.trans Olt)) Olt
    have hG' : covers R 2 c g' := ⟨hS, fun k hk i j e => rels i j k hk (hg.2 k hk i j e)⟩
    obtain ⟨i, hI⟩ := h1
    have hgmax : IsGreatest (Set.range g') (g' i) := by
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hS.monotone (hg.1.le_iff_le.1 ((hgm j).trans_eq hI.symm))
    have hB := hMin ⟨g', hG', hgmax⟩
    exact hB.trans (by
      by_cases iz : g i = 0
      · simp [g', iz]
      · simp only [g', if_neg iz]
        exact hft _ (hmem i (pos_iff_ne_zero.2 iz)))

private def HasGapSeed (R : Rows) (Y_pre Y_tail : Finset O) (u' : O) : Prop :=
  ∃ v' : O, ∃ f_pre f_tail : O → O,
    u' < v' ∧ R 2 u' v' ∧
    (∀ q ∈ Y_pre, u' < f_pre q ∧ f_pre q < v') ∧ SeedMap R Y_pre f_pre ∧
    (∀ p ∈ Y_tail, v' < f_tail p ∧ R 1 u' (f_tail p)) ∧ SeedMap R Y_tail f_tail

private theorem seedMap_comp_local {R : Rows} {Y : Finset O} {f g : O → O}
    (hf : SeedMap R Y f)
    (hg_lt : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → g (f x) < g (f y))
    (hg1 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 1 (f x) (f y) → R 1 (g (f x)) (g (f y)))
    (hg2 : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → R 2 (f x) (f y) → R 2 (g (f x)) (g (f y))) :
    SeedMap R Y (fun x => g (f x)) :=
  ⟨fun x hx y hy hxy => hg_lt x hx y hy (hf.1 x hx y hy hxy),
   fun x hx y hy hxy hr => hg1 x hx y hy (hf.1 x hx y hy hxy) (hf.2.1 x hx y hy hxy hr),
   fun x hx y hy hxy hr => hg2 x hx y hy (hf.1 x hx y hy hxy) (hf.2.2 x hx y hy hxy hr)⟩

private theorem hasGapSeed_shift_down_min1 {R : Rows} (hR : presents (· ≤ 2) false R)
    {Y_pre Y_tail : Finset O} {κ u' : O} (hMin : Min1 (R 1) κ)
    (hκu : κ < u') (hW : HasGapSeed R Y_pre Y_tail u') :
    HasGapSeed R Y_pre Y_tail (u' - κ) := by
  obtain ⟨v', f_pre, f_tail, huv, h2, hpreB, hpreM, htailB, htailM⟩ := hW
  have hsub (x : O) (hx : κ < x) : κ + (x - κ) = x ∧ 0 < x - κ := by
    have heq := Ordinal.add_sub_cancel_of_le hx.le
    refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_⟩
    rw [hz, add_zero] at heq
    exact hx.ne heq
  have hlt_sub {x y : O} (hx : κ < x) (hxy : x < y) : x - κ < y - κ := by
    rw [← add_lt_add_iff_left κ, (hsub x hx).1, (hsub y (hx.trans hxy)).1]
    exact hxy
  have hR1_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 1 x y) : R 1 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).1.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  have hR2_sub {x y : O} (hx : κ < x) (hxy : x < y) (hr : R 2 x y) : R 2 (x - κ) (y - κ) := by
    have hlt := hlt_sub hx hxy
    have h := (min1_shift_iff hR hMin (hsub x hx).2 hlt.le).2.1
    rw [(hsub x hx).1, (hsub y (hx.trans hxy)).1] at h
    exact h hr
  refine ⟨v' - κ, fun q => f_pre q - κ, fun p => f_tail p - κ,
    hlt_sub hκu huv, hR2_sub hκu huv h2, ?_, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨hlt_sub hκu (hpreB q hq).1, hlt_sub (hκu.trans (hpreB q hq).1) (hpreB q hq).2⟩
  · exact seedMap_comp_local (g := fun x => x - κ) hpreM
      (fun x hx _ _ h => hlt_sub (hκu.trans (hpreB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub (hκu.trans (hpreB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub (hκu.trans (hpreB x hx).1) h hr)
  · intro p hp
    exact ⟨hlt_sub (hκu.trans huv) (htailB p hp).1,
      hR1_sub hκu (huv.trans (htailB p hp).1) (htailB p hp).2⟩
  · exact seedMap_comp_local (g := fun x => x - κ) htailM
      (fun x hx _ _ h => hlt_sub ((hκu.trans huv).trans (htailB x hx).1) h)
      (fun x hx _ _ h hr => hR1_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)
      (fun x hx _ _ h hr => hR2_sub ((hκu.trans huv).trans (htailB x hx).1) h hr)

/-- At `b = unit = φ(2, 0)`, every block `ξ < ω ^ 2` satisfies `nuVal R unit (ξ + 1) ≤ nuVal R unit ξ + unit * 2`. -/
private theorem unit_nuVal_succ_le_add_two {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ : O} (hξ : ξ < (ω : O) ^ (2 : O)) :
    nuVal R unit (ξ + 1) ≤ nuVal R unit ξ + unit * 2 := by
  have bA : unit < A := first_veblen_lt_answer
  have bE : IsEps unit := unit_exponential_fixed
  have hphi := phi_two_full_unconditional_agreement hR
  have hkb : kappaVal R unit = unit := hphi.1.trans (kappa_fixed_below_first_veblen hR le_rfl bE |> fun h => hphi.1.symm.trans h)
  have hμb : muVal R unit = (ω : O) ^ (2 : O) := by
    have h1 := hphi.2.1
    have h2 : muBase 1 unit = (ω : O) ^ (2 : O) := by
      have h := WilkenBridgeFiniteVeblenBands.finite_band_mu_exact hR 1 (t := 0) (by
        rw [HeightThetaGammaZero.veblenShift_zero]
        exact veblen_lt_forkBase_succ_of_lt (one_lt_of_eps (veblen_isEps_of_pos_local (by exact_mod_cast Nat.succ_pos 2))).pos)
      dsimp only at h
      rw [HeightThetaGammaZero.veblenShift_zero, show ((1 + 1 : ℕ) : O) = 2 by norm_num] at h
      exact h.2.2.2.1.symm.trans h.2.2.1
    exact h1.trans h2
  have hξμ : ξ < muVal R unit := hμb.symm ▸ hξ
  have hend := nuWidth_endpoint hR bA bE hξμ
  rw [← hend]
  apply add_le_add_right
  rcases eq_zero_or_pos ξ with rfl | hξp
  · rw [nuWidth_zero hR bA bE, hkb]
    simpa only [mul_one] using mul_le_mul_right (show (1 : O) ≤ 2 by norm_num) unit
  · obtain ⟨r, hr_le, hr_eq⟩ := nuWidth_last_power hR bA bE hξp hξμ
    rw [hr_eq]
    have hr_lt : r < 2 := (opow_lt_opow_iff_right one_lt_omega0).1 (hr_le.trans_lt hξ)
    have hr_le1 : r ≤ 1 := Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using hr_lt)
    rcases eq_zero_or_pos r with rfl | hrp
    · rw [opow_zero]
      have h1lt : (1 : O) < muVal R unit := hμb.symm ▸
        ((opow_zero (ω : O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 zero_lt_two))
      have h0lt : (0 : O) < muVal R unit := zero_lt_one.trans h1lt
      have h1eq : nuWidth R unit 1 = unit := by
        have h1 := nuWidth_endpoint hR bA bE h1lt
        obtain ⟨b1, bi⟩ := admissible_epsilon bE
        have h2 := nuVal_succ_eq_lh2_add_kappa hR b1 bA bi h1lt
        have h3 := lh2_nuVal_succ_eq_self hR b1 bA bi h0lt
        rw [zero_add] at h3
        rw [h3, hkb] at h2
        exact add_left_cancel (h1.trans h2)
      rw [h1eq]
      simpa only [mul_one] using mul_le_mul_right (show (1 : O) ≤ 2 by norm_num) unit
    · have hr1 : r = 1 := le_antisymm hr_le1 (Order.one_le_iff_pos.2 hrp)
      rw [hr1, opow_one]
      have hω_lt : (ω : O) ^ (1 : O) < muVal R unit := by
        rw [hμb]
        exact (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_two
      have h1_lt_u : (1 : O) < unit := one_lt_of_eps bE
      have W := powerCap_below_base hR bA bE h1_lt_u hω_lt
      have I : powerWidthIdx R unit 1 = 1 + 1 := mul_left_cancel₀ h1_lt_u.pos.ne' W
      have hmul := powerWidthIdx_mul hR bA bE hω_lt
      rw [opow_one] at hmul
      rw [← hmul, I, one_add_one_eq_two, hkb]

/-- **Exact native terminal wall recursion across `(φ(2, 0), φ(2, 1))`**:
for every `ξ` with `φ(2, 0) < ξ < φ(2, 1)`,
`lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ)`. -/
theorem second_gap_native_wall_exact {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ ξ : O, unit < ξ → ξ < phi21 → lhVal (ε_ ξ) = ε_ ξ * (ω + 1) + lhVal (logend ξ) := by
  intro ξ
  induction ξ using Ordinal.lt_wf.induction with
  | h ξ ih =>
    intro hlo hhi
    apply le_antisymm _ (second_gap_native_wall_lower hR hlo hhi)
    have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
    have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
    have aa : ε_ ξ < A := ea_hi.trans phi21_lt_answer
    have hsec := second_gap_mu_eq_omega hR ea_lo ea_hi ep
    have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
    have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
    obtain ⟨a1, ai⟩ := admissible_epsilon ep
    have hξ0 : ξ ≠ 0 := ((one_lt_of_eps unit_exponential_fixed).pos.trans hlo).ne'
    -- Case 1: `logend ξ = 0` (`ξ` is a successor)
    by_cases hz0 : logend ξ = 0
    · rw [hz0, lhVal_zero, add_zero]
      have h1 : (lastSplit ξ).2 = 1 :=
        (logend_eq_zero_iff.1 hz0).resolve_left hξ0
      have hsp := lastSplit_spec hξ0
      let ξ_pre := (lastSplit ξ).1
      have hξ_succ : ξ = ξ_pre + 1 := by
        change ξ = (lastSplit ξ).1 + 1; rw [← h1]; exact hsp.1
      have heq : ε_ ξ = nextEps (ε_ ξ_pre) := by
        rw [hξ_succ, eps_succ_eq_nextEps_local]
      have hpre_lt : ξ_pre < phi21 := (hξ_succ ▸ lt_add_one ξ_pre).trans hhi
      have hcH : ε_ ξ_pre < towerID 1 :=
        (((veblen_right_strictMono 1) hpre_lt).trans_eq phi21_epsilon_fixed).trans phi21_lt_towerID_one
      have hcmp := nextEps_full_repaired_comparison hR hcH
      have hwall : lhVal (ε_ ξ) = (trackingPair [] (ε_ ξ)).total := by
        rw [heq]; exact hcmp.2.2.2.2.2.1
      have hrep := (second_gap_repaired_wall_reduction hlo hhi).2
      rw [hz0] at hrep
      have hz : (trackingPair [] 0).total = 0 := by
        have h := WilkenLocation.zero_wall
        unfold ExactWall at h
        rw [lhVal_zero] at h
        exact h.symm
      rw [hwall, hrep, hz, add_zero]
    -- Case 2: `0 < z := logend ξ`
    have hzp : 0 < logend ξ := pos_iff_ne_zero.2 hz0
    let z := logend ξ
    let η₀ := max (lastSplit ξ).1 unit
    have hsp := lastSplit_spec hξ0
    have hξ_split : ξ = (lastSplit ξ).1 + (ω : O) ^ z := by
      change ξ = (lastSplit ξ).1 + (ω : O) ^ logend ξ
      rw [opow_logend hξ0]
      exact hsp.1
    have hlast_lt : (lastSplit ξ).1 < ξ := by
      conv_rhs => rw [hξ_split]
      exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have hη₀_lt : η₀ < ξ := max_lt hlast_lt hlo
    have hη₀_ge_u : unit ≤ η₀ := le_max_right _ _
    let a : O := ε_ ξ
    let u : O := a * ω
    let v : O := a * (ω + 1)
    by_contra! hbad
    change v + lhVal z < lhVal a at hbad
    -- Build the tail seed `Y_tail` for `lhVal z` (necessarily nonempty since `z > 0`)
    have hz_lt_a : z < a := (logend_le_self ξ).trans_lt (lt_eps_of_between_unit_phi21 hlo hhi)
    have hA_z : z < A := hz_lt_a.trans aa
    obtain ⟨Y_tail, hY_tail_B, hY_tail_rank⟩ :=
      canonical_positive_seed_rank_le_local hR (lhVal_mem hA_z)
    have hY_tail_ne : Y_tail.Nonempty := by
      by_contra hmt
      rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hle0 : lhVal z ≤ 0 := hY_tail_rank (fun _ => 0)
        ⟨by simp [hmt], by simp [hmt], by simp [hmt]⟩ (by simp [hmt]) 0 (by simp [hmt])
      have hlh_pos : 0 < lhVal z :=
        hzp.trans_le ((le_kappaVal hR hA_z).trans (kappaVal_le_lhVal hR hA_z))
      exact hlh_pos.not_ge hle0
    -- Build the pre-anchor seed `Y_pre` for `lhVal (ε_ η₀)` (always positive since `η₀ ≥ unit`)
    have hεη₀_lt_a : ε_ η₀ < a := veblen_right_strictMono 1 hη₀_lt
    have hA_pre : ε_ η₀ < A := hεη₀_lt_a.trans aa
    have hlh_pre_lt : lhVal (ε_ η₀) < a :=
      (lhVal_lt_kappaVal_of_lt hR hεη₀_lt_a aa).trans_eq ka
    obtain ⟨Y_pre, hY_pre_B0, hY_pre_rank⟩ :=
      canonical_positive_seed_rank_le_local hR (lhVal_mem hA_pre)
    have hY_pre_B : ∀ q ∈ Y_pre, 0 < q ∧ q < a :=
      fun q hq => ⟨(hY_pre_B0 q hq).1, (hY_pre_B0 q hq).2.trans_lt hlh_pre_lt⟩
    -- Step 2a: realize the finite configuration inside `[a, lhVal a)`
    have huv : u < v := (Ordinal.isNormal_mul_right a1.pos).strictMono (lt_add_one ω)
    have h2_uv : R 2 u v := by
      simpa only [u, v, ka] using native_pair_at_mu_omega hR aa ep μa
    have hR1_u_all : ∀ y, u ≤ y → y ≤ lhVal a → R 1 u y := by
      intro y huy hyl
      have hv_eq : nuVal R a ω = u := by
        simpa only [u, ka] using native_nu_omega_exact hR aa ep μa
      have hν := nuVal_mem_nuSet hR a1 aa ai (ξ := ω) μa.ge
      have hlh1 := isLh_rowOne_eq_lhVal_of_dvd_min2 hR a1 aa ai hν.1 hν.2.1 hν.2.2
      rw [hv_eq] at hlh1
      exact (laws hR).between hlh1.1 huy hyl
    have ha_le_u : a ≤ u := Ordinal.le_mul_left a omega0_pos
    have hu_lt_lh : u < lhVal a := huv.trans (le_self_add.trans_lt hbad)
    have hv_lt_lh : v < lhVal a := le_self_add.trans_lt hbad
    have hlhz_lt_a : lhVal z < a := (lhVal_lt_kappaVal_of_lt hR hz_lt_a aa).trans_eq ka
    let Z : Finset O := ({u, v} ∪ Y_pre.image (fun q => u + q)) ∪ Y_tail.image (fun p => v + p)
    have hZ_band : ∀ y ∈ Z, kappaVal R a ≤ y ∧ y < lhVal a := by
      intro y hy
      rw [ka]
      rcases Finset.mem_union.1 hy with hy1 | hy2
      · rcases Finset.mem_union.1 hy1 with hy0 | hy_pre
        · rcases Finset.mem_insert.1 hy0 with rfl | hy0'
          · exact ⟨ha_le_u, hu_lt_lh⟩
          · rw [Finset.mem_singleton.1 hy0']
            exact ⟨ha_le_u.trans huv.le, hv_lt_lh⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy_pre
          have hqB := hY_pre_B q hq
          have huq_lt_v : u + q < v := by
            change a * ω + q < a * (ω + 1)
            rw [mul_add_one]
            exact (add_lt_add_iff_left _).2 hqB.2
          exact ⟨ha_le_u.trans le_self_add, huq_lt_v.trans hv_lt_lh⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy2
        have hpB := hY_tail_B p hp
        exact ⟨ha_le_u.trans (huv.le.trans le_self_add),
          ((add_le_add_iff_left v).2 hpB.2).trans_lt hbad⟩
    have hpull : nativePull R (kappaVal R a) (lhVal a) (fun _ _ => True) := by
      have hclause := ((RnCoreConverse313.clauses hR (lhVal_lt_coreBound aa) (kappaVal R a)).1).1
        (kappaVal_spec hR aa).2.1.1
      exact nativePull_iff.2 ((DotWilkenHeightPure.pull_one_first hclause.1).2 hclause.2)
    obtain ⟨g, ⟨hgc, _⟩, _, hg_hi, _⟩ := hpull ∅ Z (by simp) hZ_band
    simp only [Finset.empty_union] at hgc
    have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    have hvZ : v ∈ Z := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hpreZ {q : O} (hq : q ∈ Y_pre) : u + q ∈ Z :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have htailZ {p : O} (hp : p ∈ Y_tail) : v + p ∈ Z :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    have hSeed_pre_at_u : SeedMap R Y_pre (fun q => u + q) := by
      refine ⟨fun x _ y _ h => (add_lt_add_iff_left u).2 h, ?_, ?_⟩
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
          ((hY_pre_B y hy).2.le.trans_eq ka.symm)).1.2 hr
        simpa only [u, ka] using h
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai ω x y (hY_pre_B x hx).1 hxy.le
          ((hY_pre_B y hy).2.le.trans_eq ka.symm)).2.2 hr
        simpa only [u, ka] using h
    have hSeed_tail_at_v : SeedMap R Y_tail (fun p => v + p) := by
      refine ⟨fun x _ y _ h => (add_lt_add_iff_left v).2 h, ?_, ?_⟩
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).1.2 hr
        simpa only [v, ka] using h
      · intro x hx y hy hxy hr
        have h := (smallInterval_recurrence hR a1 aa ai (ω + 1) x y (hY_tail_B x hx).1 hxy.le
          (((hY_tail_B y hy).2.trans_lt hlhz_lt_a).le.trans_eq ka.symm)).2.2 hr
        simpa only [v, ka] using h
    have hgu_lt_a : g u < a := (hg_hi u huZ).trans_eq ka
    have hgu_wit : HasGapSeed R Y_pre Y_tail (g u) := by
      refine ⟨g v, fun q => g (u + q), fun p => g (v + p),
        hgc.1 u huZ v hvZ huv, hgc.2.2 u huZ v hvZ h2_uv, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hqB := hY_pre_B q hq
        have huq_lt_v : u + q < v := by
          change a * ω + q < a * (ω + 1)
          rw [mul_add_one]
          exact (add_lt_add_iff_left _).2 hqB.2
        exact ⟨hgc.1 u huZ (u + q) (hpreZ hq) (lt_add_of_pos_right u hqB.1),
          hgc.1 (u + q) (hpreZ hq) v hvZ huq_lt_v⟩
      · exact seedMap_comp_local hSeed_pre_at_u
          (fun x hx y hy h => hgc.1 _ (hpreZ hx) _ (hpreZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (hpreZ hx) _ (hpreZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (hpreZ hx) _ (hpreZ hy) hr)
      · intro p hp
        have hpB := hY_tail_B p hp
        have hv_lt_vp : v < v + p := lt_add_of_pos_right v hpB.1
        have hvp_le_lh : v + p ≤ lhVal a := ((add_le_add_iff_left v).2 hpB.2).trans hbad.le
        exact ⟨hgc.1 v hvZ (v + p) (htailZ hp) hv_lt_vp,
          hgc.2.1 u huZ (v + p) (htailZ hp) (hR1_u_all (v + p) (huv.le.trans hv_lt_vp.le) hvp_le_lh)⟩
      · exact seedMap_comp_local hSeed_tail_at_v
          (fun x hx y hy h => hgc.1 _ (htailZ hx) _ (htailZ hy) h)
          (fun x hx y hy _ hr => hgc.2.1 _ (htailZ hx) _ (htailZ hy) hr)
          (fun x hx y hy _ hr => hgc.2.2 _ (htailZ hx) _ (htailZ hy) hr)
    -- Step 2b: take minimal `u₀` realizing `HasGapSeed`
    let S : Set O := {w : O | HasGapSeed R Y_pre Y_tail w}
    let u₀ : O := sInf S
    have hLeast : IsLeast S u₀ := isLeast_csInf ⟨g u, hgu_wit⟩
    have hu₀_lt_a : u₀ < a := (hLeast.2 hgu_wit).trans_lt hgu_lt_a
    obtain ⟨v', f_pre, f_tail, hu₀v', h2', hpreB', hpreM', htailB', htailM'⟩ := hLeast.1
    let b : O := kIndex u₀
    have hb_lt_a : b < a := (lt_kappaVal_iff_kIndex_lt hR aa).1 (ka.symm ▸ hu₀_lt_a)
    have hbA : b < A := hb_lt_a.trans aa
    have hu₀_comp : u₀ ∈ RnCarlsonRecurrence.CompI R b :=
      (kIndex_eq_iff_mem_compI hR hbA).1 rfl
    have hR1_kb_u₀ : R 1 (kappaVal R b) u₀ :=
      (laws hR).between (kappaVal_spec hR hbA).2.1.1 hu₀_comp.1 hu₀_comp.2
    have hv'_le_lhb : v' ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (rows2_rows1 hR h2'))
    have htail_le_lhb (p : O) (hp : p ∈ Y_tail) : f_tail p ≤ lhVal b :=
      (kappaVal_spec hR hbA).2.1.2 ((laws hR).trans hR1_kb_u₀ (htailB' p hp).2)
    have hb_pos : 0 < b := by
      by_contra! hb0
      have hb0' : b = 0 := nonpos_iff_eq_zero.1 hb0
      rw [hb0', lhVal_zero] at hv'_le_lhb
      exact (zero_le.trans_lt hu₀v').not_ge hv'_le_lhb
    have hkb_lt_u₀ : kappaVal R b < u₀ := by
      refine hu₀_comp.1.lt_of_ne fun heq => ?_
      exact RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
        (kappaVal_spec hR hbA).1 (heq ▸ hu₀v') (heq ▸ h2')
    -- Eliminate non-epsilon `b`
    by_cases hEb : IsEps b
    swap
    · have hlhb_lt : lhVal b < kappaVal R b + kappaVal R b := by
        by_contra! hge
        have hRdouble : R 1 (kappaVal R b) (kappaVal R b + kappaVal R b) :=
          (laws hR).between (kappaVal_spec hR hbA).2.1.1 le_self_add hge
        exact hEb ((kappaVal_rowOne_double_iff_epsilon hR hb_pos hbA).1 hRdouble)
      have hu''_lt : u₀ - kappaVal R b < u₀ := by
        have hlt_kb : u₀ - kappaVal R b < kappaVal R b := by
          rw [← add_lt_add_iff_left (kappaVal R b), Ordinal.add_sub_cancel_of_le hkb_lt_u₀.le]
          exact hu₀_comp.2.trans_lt hlhb_lt
        exact hlt_kb.trans hkb_lt_u₀
      exact hu''_lt.not_ge (hLeast.2 (hasGapSeed_shift_down_min1 hR (kappaVal_spec hR hbA).1 hkb_lt_u₀ hLeast.1))
    -- Now `b` is an epsilon `< a < phi21 < Γ₀`
    have hbΓ : b < Γ₀ := (hb_lt_a.trans ea_hi).trans phi21_lt_gamma0
    have hkb : kappaVal R b = b :=
      (all_eps_below_gamma0_bridge hR hbΓ hEb).1.trans (all_eps_below_gamma0_bridge hR hbΓ hEb).2.1
    obtain ⟨b1, bi⟩ := admissible_epsilon hEb
    have hlhb_lt_bb : lhVal b < b * b := by
      have hsmall := (all_eps_below_gamma0_bridge hR hbΓ hEb).2.2.2.1
      have hwall := lhVal_lt_kappa_mul_base_of_mu_le hR hbA hEb hsmall.le
      rwa [hkb] at hwall
    -- Decompose `u₀` inside `blockJBar R b ξ_b`
    obtain ⟨ξ_b, hξ_bμ, hu₀_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hu₀_comp
    let q := slot (nuVal R b ξ_b) (kappaVal R b) u₀
    let r := rem (nuVal R b ξ_b) (kappaVal R b) u₀
    have hr_lt : r < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
    have hu₀_addr : address R b ξ_b q r = u₀ := slot_split (in_bar_lower hu₀_bar)
    have hq_lt_b : q < b := by
      have hqb_le : b * q ≤ lhVal b := by
        have h1 : kappaVal R b * q ≤ address R b ξ_b q r := le_add_self.trans le_self_add
        rw [hkb, hu₀_addr] at h1
        exact h1.trans hu₀_comp.2
      exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hqb_le.trans_lt hlhb_lt_bb)
    -- Subcase B1: `0 < r` → shift down by `grid`
    by_cases hr0 : r = 0
    swap
    · have hrp : 0 < r := pos_iff_ne_zero.2 hr0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      let grid := nuVal R b ξ_b + kappaVal R b * q
      have hgrid_u : grid + r = u₀ := hu₀_addr
      have hgrid_v : grid + tv = v' := by
        have := hv'_addr; rw [← hsame_v.1, ← hsame_v.2] at this; exact this
      have hsame_tail (p : O) (hp : p ∈ Y_tail) :
          ∃ tp < kappaVal R b, grid + tp = f_tail p := by
        have hcomp : f_tail p ∈ RnCarlsonRecurrence.CompI R b :=
          ⟨hu₀_comp.1.trans (hu₀v'.trans (htailB' p hp).1).le, htail_le_lhb p hp⟩
        obtain ⟨ζp, hζpμ, hp_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hcomp
        let sp := slot (nuVal R b ζp) (kappaVal R b) (f_tail p)
        let tp := rem (nuVal R b ζp) (kappaVal R b) (f_tail p)
        have htp_lt : tp < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
        have hp_addr : address R b ζp sp tp = f_tail p := slot_split (in_bar_lower hp_bar)
        have hsame := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζpμ hq_lt_b hr_lt htp_lt
          (Or.inr hrp) (hu₀_addr.symm ▸ hu₀_bar) (hp_addr.symm ▸ hp_bar)
          (hu₀_addr.symm ▸ hp_addr.symm ▸ (htailB' p hp).2)
        refine ⟨tp, htp_lt, ?_⟩
        rw [← hsame.1, ← hsame.2] at hp_addr; exact hp_addr
      have hsub_grid {x : O} (hx : grid < x) (hx_lt : x < grid + kappaVal R b) :
          grid + (x - grid) = x ∧ 0 < x - grid ∧ x - grid < kappaVal R b := by
        have heq := Ordinal.add_sub_cancel_of_le hx.le
        refine ⟨heq, pos_iff_ne_zero.2 fun hz => ?_, (add_lt_add_iff_left grid).1 (heq.trans_lt hx_lt)⟩
        rw [hz, add_zero] at heq; exact hx.ne heq
      have hgrid_lt_u₀ : grid < u₀ := hgrid_u ▸ lt_add_of_pos_right grid hrp
      have hv'_lt_cell : v' < grid + kappaVal R b := hgrid_v ▸ (add_lt_add_iff_left grid).2 htv_lt
      have htail_lt_cell (p : O) (hp : p ∈ Y_tail) : f_tail p < grid + kappaVal R b := by
        obtain ⟨tp, htp, heq⟩ := hsame_tail p hp; exact heq ▸ (add_lt_add_iff_left grid).2 htp
      have hlt_g {x y : O} (hx : grid < x) (hxy : x < y) : x - grid < y - grid := by
        rw [← add_lt_add_iff_left grid, Ordinal.add_sub_cancel_of_le hx.le,
          Ordinal.add_sub_cancel_of_le (hx.trans hxy).le]; exact hxy
      have hR1_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 1 x y) : R 1 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).1.1
        change R 1 (grid + (x - grid)) (grid + (y - grid)) → R 1 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hR2_g {x y : O} (hx : grid < x) (hy : y < grid + kappaVal R b) (hxy : x < y)
          (hr : R 2 x y) : R 2 (x - grid) (y - grid) := by
        have sx := hsub_grid hx (hxy.trans hy)
        have sy := hsub_grid (hx.trans hxy) hy
        have h := (positive_residue_rows (q := q) hR hbA hEb hξ_bμ sx.2.1 (hlt_g hx hxy).le
          sy.2.2.le).2.1
        change R 2 (grid + (x - grid)) (grid + (y - grid)) → R 2 (x - grid) (y - grid) at h
        rw [sx.1, sy.1] at h; exact h hr
      have hW_r : HasGapSeed R Y_pre Y_tail r := by
        have hr_eq : u₀ - grid = r := by rw [← hgrid_u, Ordinal.add_sub_cancel]
        rw [← hr_eq]
        refine ⟨v' - grid, fun q' => f_pre q' - grid, fun p => f_tail p - grid,
          hlt_g hgrid_lt_u₀ hu₀v', hR2_g hgrid_lt_u₀ hv'_lt_cell hu₀v' h2', ?_, ?_, ?_, ?_⟩
        · intro q' hq'
          exact ⟨hlt_g hgrid_lt_u₀ (hpreB' q' hq').1,
            hlt_g (hgrid_lt_u₀.trans (hpreB' q' hq').1) (hpreB' q' hq').2⟩
        · exact seedMap_comp_local (g := fun x => x - grid) hpreM'
            (fun x hx _ _ h => hlt_g (hgrid_lt_u₀.trans (hpreB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
            (fun x hx y hy h hr => hR2_g (hgrid_lt_u₀.trans (hpreB' x hx).1)
              ((hpreB' y hy).2.trans hv'_lt_cell) h hr)
        · intro p hp
          exact ⟨hlt_g (hgrid_lt_u₀.trans hu₀v') (htailB' p hp).1,
            hR1_g hgrid_lt_u₀ (htail_lt_cell p hp) (hu₀v'.trans (htailB' p hp).1) (htailB' p hp).2⟩
        · exact seedMap_comp_local (g := fun x => x - grid) htailM'
            (fun x hx _ _ h => hlt_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1) h)
            (fun x hx y hy h hr => hR1_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
            (fun x hx y hy h hr => hR2_g ((hgrid_lt_u₀.trans hu₀v').trans (htailB' x hx).1)
              (htail_lt_cell y hy) h hr)
      exact (hr_lt.trans_le hu₀_comp.1).not_ge (hLeast.2 hW_r)
    -- Subcase B2: `r = 0` and `0 < q` → impossible
    by_cases hq0 : q = 0
    swap
    · have hqp : 0 < q := pos_iff_ne_zero.2 hq0
      have hv'_comp : v' ∈ RnCarlsonRecurrence.CompI R b := ⟨hu₀_comp.1.trans hu₀v'.le, hv'_le_lhb⟩
      obtain ⟨ζv, hζvμ, hv'_bar⟩ := (mem_compI_iff_exists_blockJBar hR b1 hbA bi).1 hv'_comp
      let sv := slot (nuVal R b ζv) (kappaVal R b) v'
      let tv := rem (nuVal R b ζv) (kappaVal R b) v'
      have htv_lt : tv < kappaVal R b := rem_lt (zero_lt_one.trans (native_kappa_gt_one hR hbA hEb))
      have hv'_addr : address R b ζv sv tv = v' := slot_split (in_bar_lower hv'_bar)
      have hsame_v := non_initial_row1_same_address_cell hR hbA hEb hξ_bμ hζvμ hq_lt_b hr_lt htv_lt
        (Or.inl hqp) (hu₀_addr.symm ▸ hu₀_bar) (hv'_addr.symm ▸ hv'_bar)
        (hu₀_addr.symm ▸ hv'_addr.symm ▸ rows2_rows1 hR h2')
      have hdvd_u₀ : kappaVal R b ∣ u₀ := by
        rw [← hu₀_addr, address, hr0, add_zero]
        exact address_grid_dvd hR hbA hEb hξ_bμ q
      have hdvd_v' : kappaVal R b ∣ v' := dvd_of_rowTwo_dvd hR b1 hbA bi hdvd_u₀ h2'
      have htv0 : tv = 0 := by
        by_contra hnz
        have hgrid_dvd := address_grid_dvd hR hbA hEb hζvμ sv
        have hkp := zero_lt_one.trans (native_kappa_gt_one hR hbA hEb)
        exact no_dvd_in_cell hkp hgrid_dvd
          (hv'_addr ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 hnz))
          (hv'_addr ▸ (add_lt_add_iff_left _).2 htv_lt) hdvd_v'
      exact hu₀v'.ne (by rw [← hu₀_addr, ← hv'_addr, hsame_v.1, hsame_v.2, hr0, htv0])
    -- Subcase B3: `r = 0` and `q = 0` → `u₀ = nuVal R b ξ_b`
    have hu₀_eq_nu : u₀ = nuVal R b ξ_b := by
      simpa only [address, hq0, hr0, mul_zero, add_zero] using hu₀_addr.symm
    -- Helper: whenever `v' = u₀ + b`, `Y_pre` inside `(u₀, u₀ + b)` forces `ε_ η₀ < b`
    have hpre_forces_lt : v' = u₀ + b → ε_ η₀ < b := by
      intro hv'_add
      let g_pre : O → O := fun q' => f_pre q' - u₀
      have hg_eq (q' : O) (hq' : q' ∈ Y_pre) : u₀ + g_pre q' = f_pre q' :=
        Ordinal.add_sub_cancel_of_le (hpreB' q' hq').1.le
      have hg_pos (q' : O) (hq' : q' ∈ Y_pre) : 0 < g_pre q' :=
        pos_iff_ne_zero.2 fun hz => by
          have heq := hg_eq q' hq'; rw [hz, add_zero] at heq; exact (hpreB' q' hq').1.ne heq
      have hg_lt (q' : O) (hq' : q' ∈ Y_pre) : g_pre q' < b := by
        have hlt := (hpreB' q' hq').2
        rw [hv'_add, ← hg_eq q' hq'] at hlt
        exact (add_lt_add_iff_left u₀).1 hlt
      have hg_seed : SeedMap R Y_pre g_pre := by
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
        · rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
        · have hlt : g_pre x < g_pre y := by
            rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
          have h := (positive_residue_rows (q := 0) hR hbA hEb hξ_bμ (hg_pos x hx) hlt.le
            ((hg_lt y hy).le.trans_eq hkb.symm)).1.1
          change R 1 (nuVal R b ξ_b + kappaVal R b * 0 + g_pre x) (nuVal R b ξ_b + kappaVal R b * 0 + g_pre y) →
            R 1 (g_pre x) (g_pre y) at h
          rw [mul_zero, add_zero, ← hu₀_eq_nu, hg_eq x hx, hg_eq y hy] at h
          exact h (hpreM'.2.1 x hx y hy hxy hr)
        · have hlt : g_pre x < g_pre y := by
            rw [← add_lt_add_iff_left u₀, hg_eq x hx, hg_eq y hy]; exact hpreM'.1 x hx y hy hxy
          have h := (positive_residue_rows (q := 0) hR hbA hEb hξ_bμ (hg_pos x hx) hlt.le
            ((hg_lt y hy).le.trans_eq hkb.symm)).2.1
          change R 2 (nuVal R b ξ_b + kappaVal R b * 0 + g_pre x) (nuVal R b ξ_b + kappaVal R b * 0 + g_pre y) →
            R 2 (g_pre x) (g_pre y) at h
          rw [mul_zero, add_zero, ← hu₀_eq_nu, hg_eq x hx, hg_eq y hy] at h
          exact h (hpreM'.2.2 x hx y hy hxy hr)
      let t_pre := Y_pre.sup g_pre
      have ht_pre_lt_b : t_pre < b := (Finset.sup_lt_iff b1.pos).2 hg_lt
      have hlh_le_t : lhVal (ε_ η₀) ≤ t_pre :=
        hY_pre_rank g_pre hg_seed hg_pos t_pre (fun q' hq' => Finset.le_sup (f := g_pre) hq')
      exact ((le_kappaVal hR hA_pre).trans (kappaVal_le_lhVal hR hA_pre)).trans_lt
        (hlh_le_t.trans_lt ht_pre_lt_b)
    -- Split on `b < unit`, `b = unit`, or `unit < b`
    rcases lt_trichotomy b unit with hb_lt_u | hb_eq_u | hb_gt_u
    · -- `b < unit`: `muVal R b = ω`, so `v' = u₀ + b`, forcing `unit ≤ ε_ η₀ < b`, contradiction
      have hμb : muVal R b = ω := native_mu_eq_omega_below_phi_two hR hb_lt_u hEb
      have hξω : ξ_b = ω := by
        refine (hμb ▸ hξ_bμ).antisymm (le_of_not_gt fun hlt => ?_)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
        have hlh2_self : lh2 R (nuVal R b (n : O)) = nuVal R b (n : O) := by
          cases n with
          | zero => simpa only [Nat.cast_zero, nuVal_zero hR b1 hbA bi] using lh2_nuVal_zero hR b1 hbA bi
          | succ m =>
            simpa only [Nat.cast_succ] using
              lh2_nuVal_succ_eq_self hR b1 hbA bi (hμb.symm ▸ Ordinal.natCast_lt_omega0 m)
        have hlh2_spec := isLhK_two_lh2_of_mem_compI hR hbA (hu₀_eq_nu ▸ hu₀_comp)
        rw [hlh2_self, ← hu₀_eq_nu] at hlh2_spec
        exact hu₀v'.not_ge (hlh2_spec.2 v' h2')
      subst hξω
      have hu₀_val : u₀ = b * ω := by rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
      have hlhb_lt_next : lhVal b < b * (ω + 2) := by
        simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
      have hdvd_v' : b ∣ v' := by
        rw [← hkb]
        exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 (hu₀_eq_nu ▸ h2')).2
      obtain ⟨k, hk⟩ := hdvd_v'
      have hk_gt : ω < k := (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hu₀_val ▸ hk ▸ hu₀v')
      have hk_lt : k < ω + 2 := (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hk ▸ hv'_le_lhb.trans_lt hlhb_lt_next)
      have hk_eq : k = ω + 1 := le_antisymm
        (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt))
        (Order.add_one_le_of_lt hk_gt)
      have hv'_add : v' = u₀ + b := by rw [hk, hk_eq, mul_add_one, hu₀_val]
      have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
      have hu_le_ε : unit ≤ ε_ η₀ := unit_epsilon_fixed ▸ (veblen_right_strictMono 1).monotone hη₀_ge_u
      exact hb_lt_u.not_ge (hu_le_ε.trans hε_lt_b.le)
    · -- `b = unit`: `v' = u₀ + unit` in every case, forcing `unit ≤ ε_ η₀ < unit`, contradiction
      have hphi := phi_two_full_unconditional_agreement hR
      have hμb : muVal R b = (ω : O) ^ (2 : O) := by
        rw [hb_eq_u]
        have h1 := hphi.2.1
        have h2 : muBase 1 unit = (ω : O) ^ (2 : O) := by
          have h := finite_band_mu_exact hR 1 (t := 0) (by
            rw [HeightThetaGammaZero.veblenShift_zero]
            exact veblen_lt_forkBase_succ_of_lt (one_lt_of_eps (veblen_isEps_of_pos_local (by exact_mod_cast Nat.succ_pos 2))).pos)
          dsimp only at h
          rw [HeightThetaGammaZero.veblenShift_zero, show ((1 + 1 : ℕ) : O) = 2 by norm_num] at h
          exact h.2.2.2.1.symm.trans h.2.2.1
        exact h1.trans h2
      have hbar_v' := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hξ_bμ).1 (hu₀_eq_nu ▸ h2')
      have hdvd_v' : b ∣ v' := hkb ▸ hbar_v'.2
      have hv'_lt_add2 : v' < u₀ + b * 2 := by
        rcases (hμb ▸ hξ_bμ).lt_or_eq with hlt | heq
        · have hv'_lt_succ : v' < nuVal R b (ξ_b + 1) := by
            have hb' := hbar_v'.1
            unfold blockJBar at hb'
            rw [if_pos (hμb.symm ▸ hlt)] at hb'
            exact hb'.2
          have hstep : nuVal R b (ξ_b + 1) ≤ nuVal R b ξ_b + b * 2 := by
            rw [hb_eq_u]; exact unit_nuVal_succ_le_add_two hR hlt
          exact hv'_lt_succ.trans_le (hu₀_eq_nu ▸ hstep)
        · subst heq
          have hu₀_val : u₀ = b * (ω : O) ^ (2 : O) := by
            have hnu := nuVal_power_exact_of_small hR hbA hEb
              ((all_eps_below_gamma0_bridge hR hbΓ hEb).2.2.2.1) zero_lt_two hμb.ge
            rw [hkb] at hnu
            exact hu₀_eq_nu.trans hnu
          have hlhu : lhVal b = b * (ω : O) ^ (2 : O) + b * 2 := by
            rw [hb_eq_u, hphi.2.2.2.2, ← one_add_one_eq_two, mul_add_one, mul_one, add_assoc]
          obtain ⟨p₀, hp₀⟩ := hY_tail_ne
          have hv'_lt_lh : v' < lhVal b := (htailB' p₀ hp₀).1.trans_le (htail_le_lhb p₀ hp₀)
          rw [hlhu, ← hu₀_val] at hv'_lt_lh
          exact hv'_lt_lh
      -- From `u₀ < v' < u₀ + b * 2`, `b ∣ u₀`, and `b ∣ v'`, deduce `v' = u₀ + b`
      have hdvd_u₀ : b ∣ u₀ := by
        rw [← hkb, hu₀_eq_nu]
        exact (nuVal_mem_nuSet hR b1 hbA bi hξ_bμ).2.1
      obtain ⟨k1, hk1⟩ := hdvd_u₀
      obtain ⟨k2, hk2⟩ := hdvd_v'
      have hk1_lt : k1 < k2 :=
        (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hk1 ▸ hk2 ▸ hu₀v')
      have hk2_lt : k2 < k1 + 2 := by
        have h : b * k2 < b * (k1 + 2) := by
          rw [mul_add, ← hk1, ← hk2]; exact hv'_lt_add2
        exact (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 h
      have hk2_eq : k2 = k1 + 1 := le_antisymm
        (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk2_lt))
        (Order.add_one_le_of_lt hk1_lt)
      have hv'_add : v' = u₀ + b := by rw [hk2, hk2_eq, mul_add_one, ← hk1]
      have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
      have hu_le_ε : unit ≤ ε_ η₀ := unit_epsilon_fixed ▸ (veblen_right_strictMono 1).monotone hη₀_ge_u
      exact (hb_eq_u ▸ hε_lt_b).not_ge hu_le_ε
    · -- `unit < b < a < phi21`: `b = ε_ γ` with `unit < γ < ξ`, `muVal R b = ω`
      have hb_hi : b < phi21 := hb_lt_a.trans ea_hi
      obtain ⟨γ, hγlo, hγhi, hγeq⟩ := exists_index_between_unit_phi21 hb_gt_u hb_hi hEb
      have hγξ : γ < ξ := (veblen_right_strictMono 1).lt_iff_lt.1 (hγeq.trans_lt hb_lt_a)
      have hμb : muVal R b = ω := (second_gap_mu_eq_omega hR hb_gt_u hb_hi hEb).2.2.1
      have hlhb_eq : lhVal b = b * (ω + 1) + lhVal (logend γ) := by
        rw [← hγeq]; exact ih γ hγξ hγlo hγhi
      have hlhb_lt_next : lhVal b < b * (ω + 2) := by
        simpa only [hkb] using (terminal_wall_omega_bounds hR hbA hEb hμb).2
      have hξω : ξ_b = ω := by
        refine (hμb ▸ hξ_bμ).antisymm (le_of_not_gt fun hlt => ?_)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hlt
        have hlh2_self : lh2 R (nuVal R b (n : O)) = nuVal R b (n : O) := by
          cases n with
          | zero => simpa only [Nat.cast_zero, nuVal_zero hR b1 hbA bi] using lh2_nuVal_zero hR b1 hbA bi
          | succ m =>
            simpa only [Nat.cast_succ] using
              lh2_nuVal_succ_eq_self hR b1 hbA bi (hμb.symm ▸ Ordinal.natCast_lt_omega0 m)
        have hlh2_spec := isLhK_two_lh2_of_mem_compI hR hbA (hu₀_eq_nu ▸ hu₀_comp)
        rw [hlh2_self, ← hu₀_eq_nu] at hlh2_spec
        exact hu₀v'.not_ge (hlh2_spec.2 v' h2')
      subst hξω
      have hu₀_val : u₀ = b * ω := by rw [hu₀_eq_nu, native_nu_omega_exact hR hbA hEb hμb, hkb]
      have hdvd_v' : b ∣ v' := by
        rw [← hkb]
        exact ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 hbA bi hμb.ge).1 (hu₀_eq_nu ▸ h2')).2
      obtain ⟨k, hk⟩ := hdvd_v'
      have hk_gt : ω < k := (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hu₀_val ▸ hk ▸ hu₀v')
      have hk_lt : k < ω + 2 := (Ordinal.isNormal_mul_right b1.pos).strictMono.lt_iff_lt.1 (hk ▸ hv'_le_lhb.trans_lt hlhb_lt_next)
      have hk_eq : k = ω + 1 := le_antisymm
        (Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt))
        (Order.add_one_le_of_lt hk_gt)
      have hv'_val : v' = b * (ω + 1) := by rw [hk, hk_eq]
      have hv'_add : v' = u₀ + b := by rw [hv'_val, mul_add_one, hu₀_val]
      have hε_lt_b : ε_ η₀ < b := hpre_forces_lt hv'_add
      have hη₀_lt_γ : η₀ < γ :=
        (veblen_right_strictMono 1).lt_iff_lt.1 (by
          rw [HeightThetaGammaZero.veblen_one_eq_epsilon, HeightThetaGammaZero.veblen_one_eq_epsilon, hγeq]
          exact hε_lt_b)
      have hlogend_lt : logend γ < z :=
        logend_lt_of_between_lastSplit hξ0 ((le_max_left _ _).trans_lt hη₀_lt_γ) hγξ
      -- Deduce `lhVal z ≤ lhVal (logend γ)` using `Y_tail` — contradiction!
      let g_tail : O → O := fun p => f_tail p - b * (ω + 1)
      have hg_tail_eq (p : O) (hp : p ∈ Y_tail) : b * (ω + 1) + g_tail p = f_tail p :=
        Ordinal.add_sub_cancel_of_le (hv'_val ▸ (htailB' p hp).1.le)
      have hg_tail_pos (p : O) (hp : p ∈ Y_tail) : 0 < g_tail p :=
        pos_iff_ne_zero.2 fun hz => by
          have heq := hg_tail_eq p hp; rw [hz, add_zero] at heq; exact (hv'_val ▸ (htailB' p hp).1).ne heq
      have hg_tail_le (p : O) (hp : p ∈ Y_tail) : g_tail p ≤ lhVal (logend γ) := by
        have hle := htail_le_lhb p hp
        rw [hlhb_eq, ← hg_tail_eq p hp] at hle
        exact (add_le_add_iff_left _).1 hle
      have hlh_logγ_lt_b : lhVal (logend γ) < b := by
        have hlt : logend γ < b := (logend_le_self γ).trans_lt (hγeq ▸ lt_eps_of_between_unit_phi21 hγlo hγhi)
        exact (lhVal_lt_kappaVal_of_lt hR hlt hbA).trans_eq hkb
      have hg_tail_seed : SeedMap R Y_tail g_tail := by
        refine ⟨fun x hx y hy hxy => ?_, fun x hx y hy hxy hr => ?_, fun x hx y hy hxy hr => ?_⟩
        · rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
          exact htailM'.1 x hx y hy hxy
        · have hlt : g_tail x < g_tail y := by
            rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
            exact htailM'.1 x hx y hy hxy
          have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
            (hg_tail_pos x hx) hlt.le
            (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b).le.trans_eq hkb.symm)).1.1
          rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
          exact h (htailM'.2.1 x hx y hy hxy hr)
        · have hlt : g_tail x < g_tail y := by
            rw [← add_lt_add_iff_left (b * (ω + 1)), hg_tail_eq x hx, hg_tail_eq y hy]
            exact htailM'.1 x hx y hy hxy
          have h := (smallInterval_recurrence hR b1 hbA bi (ω + 1) (g_tail x) (g_tail y)
            (hg_tail_pos x hx) hlt.le
            (((hg_tail_le y hy).trans_lt hlh_logγ_lt_b).le.trans_eq hkb.symm)).2.1
          rw [hkb, hg_tail_eq x hx, hg_tail_eq y hy] at h
          exact h (htailM'.2.2 x hx y hy hxy hr)
      have hcontra : lhVal z ≤ lhVal (logend γ) :=
        hY_tail_rank g_tail hg_tail_seed hg_tail_pos (lhVal (logend γ)) hg_tail_le
      have hstrict : lhVal (logend γ) < lhVal z :=
        (lhVal_lt_kappaVal_of_lt hR hlogend_lt hA_z).trans_le (kappaVal_le_lhVal hR hA_z)
      exact hstrict.not_ge hcontra

/-- **Unconditional all-ordinals agreement below `φ(2, 1)`**:
for EVERY ordinal `x < φ(2, 1)` (every principal and non-principal ordinal alike),
`kappaVal R x = fixedOps.kappa [] x` and `ExactWall x` (`lhVal x = (trackingPair [] x).total`). -/
theorem below_phi_two_one_unconditional {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ x < phi21, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  intro x
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    intro hx
    have hlim : IsSuccLimit phi21 :=
      NativeMuFirstLevel.eps_limit phi21_isEps (one_lt_of_eps phi21_isEps).pos
    have hx1_le : x + 1 ≤ phi21 := (hlim.add_one_lt hx).le
    have hx1_Γ : x + 1 ≤ Γ₀ := hx1_le.trans phi21_lt_gamma0.le
    refine (all_walls_below_gamma0_iff_limit_eps hR hx1_Γ).2
      (fun α hα hαE _ => ?_) x (lt_add_one x)
    have hα_lt : α < phi21 := hα.trans_le hx1_le
    rcases lt_trichotomy α unit with hlt | rfl | hgt
    · exact (below_phi_two_unconditional hR α hlt).2
    · exact (phi_two_full_unconditional_agreement hR).2.2.2.1
    · obtain ⟨ξ, hξlo, hξhi, rfl⟩ := exists_index_between_unit_phi21 hgt hα_lt hαE
      have hlog_lt : logend ξ < ε_ ξ :=
        (logend_le_self ξ).trans_lt (lt_eps_of_between_unit_phi21 hξlo hξhi)
      have hlog_lt_x : logend ξ < x := hlog_lt.trans_le (Order.lt_add_one_iff.1 hα)
      have hIH_log : ExactWall (logend ξ) := (ih (logend ξ) hlog_lt_x (hlog_lt_x.trans hx)).2
      unfold ExactWall at hIH_log ⊢
      rw [second_gap_native_wall_exact hR ξ hξlo hξhi,
        (second_gap_repaired_wall_reduction hξlo hξhi).2, hIH_log]

/-- Exact native `lh2` at the terminal `ν`-block on `(φ(2, 0), φ(2, 1))`. -/
theorem second_gap_native_lh2 {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    lh2 R (nuVal R (ε_ ξ) (muVal R (ε_ ξ))) = ε_ ξ * (ω + 1) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have aa : ε_ ξ < A := ea_hi.trans phi21_lt_answer
  have hsec := second_gap_mu_eq_omega hR ea_lo ea_hi ep
  have ka : kappaVal R (ε_ ξ) = ε_ ξ := hsec.1.trans hsec.2.1
  have μa : muVal R (ε_ ξ) = ω := hsec.2.2.1
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have hnu : nuVal R (ε_ ξ) ω = ε_ ξ * ω := by
    have h := native_nu_omega_exact hR aa ep μa
    rwa [ka] at h
  have hN := nuVal_mem_nuSet hR a1 aa ai (ξ := ω) μa.ge
  have hlh2_spec := isLhK_two_lh2_of_mem_compI hR aa hN.1
  have h2_pair : R 2 (nuVal R (ε_ ξ) ω) (ε_ ξ * (ω + 1)) := by
    rw [hnu]
    simpa only [ka] using native_pair_at_mu_omega hR aa ep μa
  rw [μa]
  apply le_antisymm
  · have hbar := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai μa.ge).1 hlh2_spec.1
    have hdvd : ε_ ξ ∣ lh2 R (nuVal R (ε_ ξ) ω) := by
      simpa only [ka] using hbar.2
    obtain ⟨k, hk⟩ := hdvd
    have hlt_next : lhVal (ε_ ξ) < ε_ ξ * (ω + 2) := by
      simpa only [ka] using (terminal_wall_omega_bounds hR aa ep μa).2
    have hle_lh : lh2 R (nuVal R (ε_ ξ) ω) ≤ lhVal (ε_ ξ) :=
      (nuVal_le_lh2_le_lhVal hR a1 aa ai (ξ := ω) μa.ge).2.1
    have hk_lt : k < ω + 2 :=
      (Ordinal.isNormal_mul_right a1.pos).strictMono.lt_iff_lt.1 (hk ▸ hle_lh.trans_lt hlt_next)
    have hk_le : k ≤ ω + 1 :=
      Order.lt_add_one_iff.1 (by simpa only [add_assoc, one_add_one_eq_two] using hk_lt)
    rw [hk]
    exact mul_le_mul_right hk_le (ε_ ξ)
  · exact hlh2_spec.2 _ h2_pair

/-- **Unconditional full 5-way agreement at every epsilon ordinal in `(φ(2, 0), φ(2, 1))`**. -/
theorem second_gap_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    kappaVal R (ε_ ξ) = fixedOps.kappa [] (ε_ ξ) ∧
    muVal R (ε_ ξ) = muBase 1 (ε_ ξ) ∧
    (∀ j ≤ muVal R (ε_ ξ), nuVal R (ε_ ξ) j = fixedOps.nu [ε_ ξ] j) ∧
    ExactWall (ε_ ξ) ∧
    lh2 R (nuVal R (ε_ ξ) (muVal R (ε_ ξ))) = ε_ ξ * (ω + 1) := by
  have ⟨ea_lo, ea_hi⟩ := eps_between_unit_phi21 hlo hhi
  have ep : IsEps (ε_ ξ) := omega0_opow_epsilon _
  have hsec := second_gap_mu_eq_omega hR ea_lo ea_hi ep
  have hseg := below_phi_two_one_unconditional hR (ε_ ξ) ea_hi
  refine ⟨hseg.1, hsec.2.2.2.1, ?_, hseg.2, second_gap_native_lh2 hR hlo hhi⟩
  intro j hj
  exact hsec.2.2.2.2 j (hsec.2.2.1 ▸ hj)

/-- **Unconditional `WilkenLocation.Agreement` at every epsilon ordinal in `(φ(2, 0), φ(2, 1))`**. -/
theorem second_gap_agreement_wilken {R : Rows} (hR : presents (· ≤ 2) false R)
    {ξ : O} (hlo : unit < ξ) (hhi : ξ < phi21) :
    Agreement R (ε_ ξ) := by
  obtain ⟨hK, hM, hN, hW, _⟩ := second_gap_full_agreement hR hlo hhi
  exact ⟨hK, hM, hN, hW⟩

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def n3 : NONote := NONote.ofNat 3
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2 + n2
private def nW3 : NONote := NONote.oadd n3 1 0 ONote.NFBelow.zero
private def nW3p3 : NONote := nW3 + n3

/-- `< ε₀` kernel check: `endpoint ω = ω + 1` (matches `logend (φ(2,0) + ω) = 1` / `ω^ω` tail `lhVal ω = ω + 1`). -/
theorem r1calc_omega_wall :
    endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω^2) = ω^2 + 2` (matches `logend (φ(2,0) + ω^(ω^2)) = ω^2`). -/
theorem r1calc_omega_sq_wall :
    endpoint nW2.val = nW2p2.val ∧ intervalCheck nW2 nW2p2 = true := by decide

/-- `< ε₀` kernel check: `endpoint (ω^3) = ω^3 + 3`. -/
theorem r1calc_omega_cube_wall :
    endpoint nW3.val = nW3p3.val ∧ intervalCheck nW3 nW3p3 = true := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls

#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.native_mu_lt_power_between_zero_and_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.gap_mu_agreement_below_veblen_one
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_mu_eq_omega
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.exists_index_between_unit_phi21
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_repaired_wall_reduction
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_native_wall_lower_of_dvd
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_native_wall_lower
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_native_wall_exact
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.below_phi_two_one_unconditional
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_native_lh2
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_full_agreement
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.second_gap_agreement_wilken
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.r1calc_omega_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.r1calc_omega_sq_wall
#print axioms LogicUnity.CrossRepo.WilkenBridgeVeblenGapMuWalls.r1calc_omega_cube_wall
