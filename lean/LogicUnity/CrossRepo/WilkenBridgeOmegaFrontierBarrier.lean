import LogicUnity.CrossRepo.WilkenBridgeHighMuBarrier
import LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls
import LogicUnity.CrossRepo.WilkenBridgeFiniteBandAllIndices
import R1Calculator

/-!
# WILKEN-BRIDGE: Universal `postEps p ω` High-`μ` Barrier, Exact Two-Point Dichotomy at
`ε_(φ(2, ω) + ω)`, Least High-`μ` Anatomy After `φ(n + 1, ω)`, and Transfinite / Finite-Band
Repaired-≤-Native Wall Lift to `ε_(φ(2, ω) + ω)`

Advances `ROADMAP.md` Queue #2 (**WILKEN-BRIDGE**) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Universal `postEps p ω` High-`μ` Barrier for EVERY `n ≥ 1` and EVERY epsilon `p < φ(n + 2, 0)`
   (`Section 1`):**
   - `postEps_omega_highMuBounded`: unconditionally, for every `n ≥ 1` and every epsilon
     `p < forkBase (n + 1) = φ(n + 2, 0)`, `HighMuBounded R n (postEps p ω)` holds with witness `j = p`
     (without any prior `GapMuBound` hypothesis below `p`, since every epsilon in `(p, postEps p ω)`
     is a finite `nextEps`-iterate of `p` and therefore has `muVal = ω < ω ^ (n + 1)`).
   - `postEps_omega_mu_and_wall_bound`: unconditionally at `e := postEps p ω`:
     `muVal R e ≤ ω ^ (n + 1)`, `lhVal e ≤ e * ω ^ (n + 1) + e * (n + 1)`, and
     `muVal R e = ω ^ (n + 1) → lhVal e = e * ω ^ (n + 1) + e * (n + 1)`.
   - `veblen_any_add_omega_mu_and_wall_bound`: specialization to `e := ε_(φ(n + 1, t) + ω)` for
     **every** `n ≥ 1` and **every** `t < φ(n + 2, 0)`.
   - `phi_two_any_add_omega_dichotomy`: for **every** `t < φ(3, 0)`, at `e := ε_(φ(2, t) + ω)`,
     unconditionally `muVal R e = ω ∨ (muVal R e = ω ^ 2 ∧ lhVal e = e * ω ^ 2 + e * 2)`.

2. **Exact Two-Point Dichotomy, 5-Way Equivalence & Least High-`μ` Anatomy at the All-Ordinals
   Frontier `ε_(φ(2, ω) + ω)` and Every `φ(n + 1, ω)` (`Section 2`):**
   - `veblen_omega_plus_omega_mu_and_wall_bound`: unconditional barrier at `ε_(φ(n + 1, ω) + ω)`
     for every `n ≥ 1`.
   - `phi_two_omega_plus_omega_dichotomy`: unconditionally at `e := ε_(φ(2, ω) + ω)`, EITHER
     `(muVal R e = ω ∧ lhVal e = e * (ω + 1) + 1 ∧ ExactWall e ∧ Agreement R e)` OR
     `(muVal R e = ω ^ 2 ∧ lhVal e = e * ω ^ 2 + e * 2)`.
   - `phi_two_omega_plus_omega_five_way_equivalence`:
     `muVal R e < ω ^ 2 ↔ muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`.
   - `least_high_mu_after_veblen_omega_exact` & `phi_two_omega_plus_one_least_high_mu_anatomy`:
     for every `n ≥ 1`, any least epsilon `a ∈ (φ(n + 1, ω), φ(n + 2, 0))` with
     `ω ^ (n + 1) ≤ muVal R a` is a limit epsilon `a ≥ ε_(φ(n + 1, ω) + ω)` with exact
     `muVal R a = ω ^ (n + 1)` and exact zero-tail wall `lhVal a = a * ω ^ (n + 1) + a * (n + 1)`.

3. **Unconditional Repaired-≤-Native Wall Lift to `ε_(φ(2, ω) + ω)` and Higher Finite-Band Anchors
   (`Section 3`):**
   - `veblen_zero_repaired_le_native_of_lastExp_lt_eps_phi_two_omega_plus_omega` and
     `veblen_zero_repaired_le_native_below_eps_phi_two_omega_plus_omega`: lifts unconditional
     `(trackingPair [] (φ(γ, 0))).total ≤ lhVal (φ(γ, 0))` from `γ < φ(2, 0)` all the way to
     every `0 < γ < Γ₀` with `lastExp γ < ε_(φ(2, ω) + ω)` (in particular all `0 < γ < ε_(φ(2, ω) + ω)`).
   - `finite_band_repaired_le_native_of_logend_lt_eps_phi_two_omega_plus_omega`: lifts
     `(trackingPair [] (φ(n + 1, t))).total ≤ lhVal (φ(n + 1, t))` from `logend t < ε_(φ(2, 1) + ω)`
     to `logend t < ε_(φ(2, ω) + ω)` for all `n ≥ 1` and `t < φ(n + 2, 0)`.
   - `phi_at_veblen_nat_zero_repaired_le_native` and `phi_at_veblen_omega_zero_repaired_le_native`:
     explicit unconditional repaired-wall formulas and `(trackingPair [] a).total ≤ lhVal a`
     at `φ(φ(n + 1, k), 0)` (`n ≥ 1, k : ℕ`) and `φ(φ(n + 1, ω), 0)` (`n ≥ 1`).

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 4`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeOmegaFrontierBarrier

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenHeight
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt isSuccLimit_gamma0_local omega0_lt_gamma0_local)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open HeightStopsNextEpsIter (nextEpsIter_nat_eq_iterate)
open DotWilkenBridgeFiniteVeblenUpper (forkBase)
open Wilken2021W98RecursiveEmptyScopeKappa (trackingPair)
open WilkenBridgeHighMuBarrier (HighMuBounded highMuBounded_mu_and_wall_bound)
open WilkenBridgePhiOneExactWalls (eps_fixed_add_omega_eq_postEps)
open WilkenBridgePostLandmarkFirstBandNativeWalls (nextEps_iter_agreement_below_BHO)
open WilkenBridgePostFixedVeblenBand (postEps postEps_zero postEps_limit)
open WilkenBridgeFiniteVeblenNativeWalls (veblen_lt_forkBase_succ
  finite_band_repaired_le_native_of_logend)
open WilkenBridgeNestedForkGapMu (finite_band_nat_full_agreement finite_band_omega_full_agreement)
open WilkenBridgePhiTwoOmegaExactWalls (phi2Omega phi2Omega_isEps
  exactWall_and_kappa_below_eps_phi_two_omega_plus_omega
  phi_two_omega_plus_omega_four_way_equivalence)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_of_isEps
  veblen_zero_repaired_global_wall_exact)
open WilkenBridgeTransfiniteLastExpNativeWalls (veblen_zero_repaired_le_native_of_lastExp)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Universal `postEps p ω` High-`μ` Barrier Below `φ(n + 2, 0)` -/

private theorem gamma0_lt_towerID_one : (Γ₀ : O) < towerID 1 :=
  DotWilkenBridgePairedGammaFan.first_paired_arithmetic_base_is_gamma ▸
    DotWilkenBridgeBHOArithmeticDonors.donor_lt_BHO 2

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem forkBase_lt_answer (n : ℕ) : forkBase n < A :=
  (forkBase_lt_gamma0 n).trans RnGammaZero.gamma0_lt_canonicalAnswer

private theorem veblen_isEps_nat (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) t)

private theorem omega_lt_forkBase_succ (n : ℕ) : (ω : O) < forkBase (n + 1) := by
  have heps : IsEps (forkBase (n + 1)) := veblen_isEps_nat (n + 1) 0
  have h1 : (1 : O) < forkBase (n + 1) := one_lt_of_eps heps
  calc (ω : O) = (ω : O) ^ (1 : O) := (opow_one ω).symm
    _ < (ω : O) ^ forkBase (n + 1) := (Ordinal.isNormal_opow one_lt_omega0).strictMono h1
    _ = forkBase (n + 1) := heps

private theorem postEps_omega_lt_forkBase_succ (n : ℕ) {p : O}
    (hp : p < forkBase (n + 1)) : postEps p ω < forkBase (n + 1) := by
  have h1lt : (1 : O) < ((n + 2 : ℕ) : O) := by exact_mod_cast (show 1 < n + 2 by omega)
  have hfix : ε_ (forkBase (n + 1)) = forkBase (n + 1) := by
    change veblen 1 (veblen ((n + 2 : ℕ) : O) 0) = veblen ((n + 2 : ℕ) : O) 0
    exact veblen_veblen_of_lt h1lt 0
  have hle : postEps p ω ≤ ε_ (p + ω) := by
    rw [postEps_limit p isSuccLimit_omega0]
    refine Ordinal.iSup_le fun ⟨δ, hδω⟩ => ?_
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
    have hpost_k : postEps p (k : O) = nextEps^[k + 1] p := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    rw [hpost_k]
    have hmem : ∀ m : ℕ, nextEps^[m] p ≤ ε_ (p + (m : O)) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
        rw [← HeightThetaGammaZero.veblen_one_eq_epsilon]
        exact (veblen_right_strictMono 1).id_le p
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hE : IsEps (ε_ (p + ((m + 1 : ℕ) : O))) := by
          change (ω : O) ^ (ε_ (p + ((m + 1 : ℕ) : O))) = ε_ (p + ((m + 1 : ℕ) : O))
          rw [← veblen_zero_apply, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
          exact veblen_veblen_of_lt zero_lt_one _
        have hlt : nextEps^[m] p < ε_ (p + ((m + 1 : ℕ) : O)) :=
          ih.trans_lt (by
            rw [← HeightThetaGammaZero.veblen_one_eq_epsilon,
              ← HeightThetaGammaZero.veblen_one_eq_epsilon]
            exact veblen_right_strictMono 1
              ((add_lt_add_iff_left p).2 (by rw [Nat.cast_succ]; exact lt_add_one _)))
        exact nextEps_le_of_lt_eps hlt hE
    refine (hmem (k + 1)).trans ?_
    rw [← HeightThetaGammaZero.veblen_one_eq_epsilon, ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact (veblen_right_strictMono 1).monotone
      ((add_le_add_iff_left p).2 (natCast_lt_omega0 (k + 1)).le)
  have hsum_lt : p + ω < forkBase (n + 1) := by
    have hP : IsPrincipal (· + ·) (forkBase (n + 1)) := by
      have hE : (ω : O) ^ forkBase (n + 1) = forkBase (n + 1) := veblen_isEps_nat (n + 1) 0
      rw [← hE]
      exact isPrincipal_add_omega0_opow (forkBase (n + 1))
    exact hP hp (omega_lt_forkBase_succ n)
  have hε_lt : ε_ (p + ω) < forkBase (n + 1) := by
    rw [← hfix, ← HeightThetaGammaZero.veblen_one_eq_epsilon,
      ← HeightThetaGammaZero.veblen_one_eq_epsilon]
    exact veblen_right_strictMono 1 hsum_lt
  exact hle.trans_lt hε_lt

private theorem postEps_omega_isEps (p : O) : IsEps (postEps p ω) := by
  have hlim : postEps p ω = ⨆ δ : Set.Iio (ω : O), postEps p δ.1 :=
    postEps_limit p isSuccLimit_omega0
  haveI : Nonempty (Set.Iio (ω : O)) := ⟨⟨0, omega0_pos⟩⟩
  change (ω : O) ^ postEps p ω = postEps p ω
  rw [hlim, (Ordinal.isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  refine le_antisymm ?_ ?_
  · refine Ordinal.iSup_le fun ⟨δ, hδω⟩ => ?_
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
    have hpost_k : postEps p (k : O) = nextEps^[k + 1] p := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    have hE : IsEps (postEps p (k : O)) := by
      rw [hpost_k, Function.iterate_succ_apply']
      exact nextEps_isEps _
    rw [hE]
    exact Ordinal.le_iSup (fun d : Set.Iio (ω : O) => postEps p d.1) ⟨(k : O), hδω⟩
  · refine Ordinal.iSup_le fun ⟨δ, hδω⟩ => ?_
    exact (Ordinal.right_le_opow _ one_lt_omega0).trans
      (Ordinal.le_iSup (fun d : Set.Iio (ω : O) => (ω : O) ^ postEps p d.1) ⟨δ, hδω⟩)

private theorem mem_nextEps_orbit_of_lt_postEps_omega {p β : O}
    (hpβ : p < β) (hβ : β < postEps p ω) (hE : IsEps β) :
    ∃ r : ℕ, β = nextEps^[r + 1] p := by
  rw [postEps_limit p isSuccLimit_omega0, Ordinal.lt_iSup_iff] at hβ
  obtain ⟨⟨δ, hδω⟩, hβδ⟩ := hβ
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδω
  have hpost_k : postEps p (k : O) = nextEps^[k + 1] p := by
    rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
  rw [hpost_k] at hβδ
  have hmem_orbit : ∀ m : ℕ, ∀ x : O, p < x → x < nextEps^[m] p → IsEps x →
      ∃ r : ℕ, x = nextEps^[r + 1] p := by
    intro m
    induction m with
    | zero => intro x h1 h2 _; exact absurd (h1.trans h2) (lt_irrefl _)
    | succ m ih =>
      intro x hpx hxlt hEx
      rw [Function.iterate_succ_apply'] at hxlt
      rcases lt_or_ge x (nextEps^[m] p) with hlt' | hge'
      · exact ih x hpx hlt' hEx
      · rcases hge'.eq_or_lt with rfl | hgt''
        · cases m with
          | zero => exact absurd hpx (lt_irrefl _)
          | succ r => exact ⟨r, rfl⟩
        · exact absurd (nextEps_le_of_lt_eps hgt'' hEx) hxlt.not_ge
  exact hmem_orbit (k + 1) β hpβ hβδ hE

/-- **Universal `HighMuBounded` at `postEps p ω` for EVERY `n ≥ 1` and EVERY `p < φ(n + 2, 0)`**:
no `GapMuBound` hypothesis below `p` is needed — witness `j = p` directly, since every epsilon
in `(p, postEps p ω)` is a finite `nextEps`-iterate of `p` and thus has `muVal = ω < ω ^ (n + 1)`. -/
theorem postEps_omega_highMuBounded {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {p : O} (hp : p < forkBase (n + 1)) :
    HighMuBounded R n (postEps p ω) := by
  have hp_lt : p < postEps p ω := by
    have h0 : p < postEps p 0 := by rw [postEps_zero]; exact lt_nextEps p
    rw [postEps_limit p isSuccLimit_omega0]
    exact h0.trans_le
      (Ordinal.le_iSup (fun d : Set.Iio (ω : O) => postEps p d.1) ⟨0, omega0_pos⟩)
  have hpBHO : p < towerID 1 :=
    hp.trans ((forkBase_lt_gamma0 (n + 1)).trans gamma0_lt_towerID_one)
  have h1lt : (1 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hω_lt : (ω : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    conv_lhs => rw [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono h1lt
  refine ⟨p, hp_lt, fun β hβ hEβ hμβ => ?_⟩
  by_contra! hgt
  obtain ⟨r, rfl⟩ := mem_nextEps_orbit_of_lt_postEps_omega hgt hβ hEβ
  have hck := nextEps_iter_agreement_below_BHO hR hpBHO r
  have hpost_r : postEps p (r : O) = nextEps^[r + 1] p := by
    rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
  have hμ_eq : muVal R (nextEps^[r + 1] p) = ω := hpost_r ▸ hck.2.2.2.1
  rw [hμ_eq] at hμβ
  exact hω_lt.not_ge hμβ

/-- **Universal `postEps p ω` High-`μ` Barrier for EVERY `n ≥ 1` and EVERY `p < φ(n + 2, 0)`**:
unconditionally at `e := postEps p ω`:
1. `muVal R e ≤ ω ^ (n + 1)` (rules out every jump strictly above `ω ^ (n + 1)`),
2. `lhVal e ≤ e * ω ^ (n + 1) + e * (n + 1)`, and
3. `muVal R e = ω ^ (n + 1) → lhVal e = e * ω ^ (n + 1) + e * (n + 1)`. -/
theorem postEps_omega_mu_and_wall_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {p : O} (hp : p < forkBase (n + 1)) :
    let e := postEps p ω
    muVal R e ≤ (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal e ≤ e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O) ∧
    (muVal R e = (ω : O) ^ ((n + 1 : ℕ) : O) →
      lhVal e = e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O)) :=
  highMuBounded_mu_and_wall_bound hR n
    (postEps_omega_lt_forkBase_succ n hp)
    (postEps_omega_isEps p)
    (postEps_omega_highMuBounded hR n hn hp)

/-- Specialization to `e := ε_(φ(n + 1, t) + ω)` for **every** `n ≥ 1` and **every**
`t < φ(n + 2, 0)`. -/
theorem veblen_any_add_omega_mu_and_wall_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {t : O} (ht : t < forkBase (n + 1)) :
    let e := ε_ (veblen ((n + 1 : ℕ) : O) t + ω)
    muVal R e ≤ (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal e ≤ e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O) ∧
    (muVal R e = (ω : O) ^ ((n + 1 : ℕ) : O) →
      lhVal e = e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O)) := by
  dsimp only
  have h1lt : (1 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hfix : ε_ (veblen ((n + 1 : ℕ) : O) t) = veblen ((n + 1 : ℕ) : O) t := by
    change veblen 1 (veblen ((n + 1 : ℕ) : O) t) = veblen ((n + 1 : ℕ) : O) t
    exact veblen_veblen_of_lt h1lt t
  rw [eps_fixed_add_omega_eq_postEps hfix]
  exact postEps_omega_mu_and_wall_bound hR n hn (veblen_lt_forkBase_succ n ht)

/-- **Unconditional two-point `μ`/wall dichotomy at `ε_(φ(2, t) + ω)` for EVERY `t < φ(3, 0)`**:
either `muVal R e = ω`, OR `muVal R e = ω ^ 2` with exact zero-tail wall `lhVal e = e * ω ^ 2 + e * 2`. -/
theorem phi_two_any_add_omega_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R)
    {t : O} (ht : t < forkBase 2) :
    let e := ε_ (veblen 2 t + ω)
    muVal R e = ω ∨
    (muVal R e = (ω : O) ^ (2 : O) ∧ lhVal e = e * (ω : O) ^ (2 : O) + e * 2) := by
  dsimp only
  have h2 : ((1 + 1 : ℕ) : O) = 2 := by norm_num
  have hB := veblen_any_add_omega_mu_and_wall_bound hR 1 le_rfl ht
  dsimp only at hB
  rw [h2] at hB
  have hfix : ε_ (veblen 2 t) = veblen 2 t := by
    change veblen 1 (veblen 2 t) = veblen 2 t
    exact veblen_veblen_of_lt (by norm_num) t
  have he_eq : ε_ (veblen 2 t + ω) = postEps (veblen 2 t) ω :=
    eps_fixed_add_omega_eq_postEps hfix
  have heE : IsEps (ε_ (veblen 2 t + ω)) := he_eq ▸ postEps_omega_isEps (veblen 2 t)
  have heA : ε_ (veblen 2 t + ω) < A :=
    (he_eq ▸ postEps_omega_lt_forkBase_succ 1 (veblen_lt_forkBase_succ 1 ht)).trans
      (forkBase_lt_answer 2)
  obtain ⟨ξ, _, hξ⟩ := muVal_exists_opow hR heA heE
  have hωle : (ω : O) ≤ muVal R (ε_ (veblen 2 t + ω)) := omega0_le_muVal hR heA heE
  have h1le : (1 : O) ≤ ξ := by
    have hωle' : (ω : O) ^ (1 : O) ≤ (ω : O) ^ ξ := by
      simpa only [Ordinal.opow_one, ← hξ] using hωle
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 hωle'
  have hle2 : ξ ≤ 2 := by
    have hμle := hB.1
    rw [hξ] at hμle
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.le_iff_le.1 hμle
  rcases h1le.eq_or_lt with h1eq | h1lt
  · left
    rw [hξ, ← h1eq, Ordinal.opow_one]
  · right
    have h2le : (2 : O) ≤ ξ := by
      have h11 : (1 : O) + 1 = 2 := by norm_num
      rw [← h11]
      exact Order.add_one_le_of_lt h1lt
    have hξ2 : ξ = 2 := le_antisymm hle2 h2le
    have hμ2 : muVal R (ε_ (veblen 2 t + ω)) = (ω : O) ^ (2 : O) := by rw [hξ, hξ2]
    exact ⟨hμ2, hB.2.2 hμ2⟩

/-! ### Section 2: Exact Two-Point Dichotomy, 5-Way Equivalence & Least High-`μ` Anatomy at `ε_(φ(2, ω) + ω)` -/

/-- Unconditional high-`μ` barrier at `e = ε_(φ(n + 1, ω) + ω)` for every `n ≥ 1`. -/
theorem veblen_omega_plus_omega_mu_and_wall_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let e := ε_ (veblen ((n + 1 : ℕ) : O) ω + ω)
    muVal R e ≤ (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal e ≤ e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O) ∧
    (muVal R e = (ω : O) ^ ((n + 1 : ℕ) : O) →
      lhVal e = e * (ω : O) ^ ((n + 1 : ℕ) : O) + e * ((n + 1 : ℕ) : O)) :=
  veblen_any_add_omega_mu_and_wall_bound hR n hn (omega_lt_forkBase_succ n)

/-- **Unconditional exact two-point dichotomy at the new all-ordinals frontier `e = ε_(φ(2, ω) + ω)`**:
either `e` has Wilken's value `muVal R e = ω` with exact wall `e * (ω + 1) + 1`, `ExactWall e`,
and full `Agreement R e`, OR `muVal R e = ω ^ 2` with exact zero-tail terminal wall
`lhVal e = e * ω ^ 2 + e * 2`. -/
theorem phi_two_omega_plus_omega_dichotomy {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi2Omega + ω)
    (muVal R e = ω ∧ lhVal e = e * (ω + 1) + 1 ∧ ExactWall e ∧ Agreement R e) ∨
    (muVal R e = (ω : O) ^ (2 : O) ∧ lhVal e = e * (ω : O) ^ (2 : O) + e * 2) := by
  dsimp only
  rcases phi_two_any_add_omega_dichotomy hR (omega_lt_forkBase_succ 1) with hω | hsq
  · left
    have h4 := phi_two_omega_plus_omega_four_way_equivalence hR
    dsimp only at h4
    have hW := h4.1.1 hω
    have hEW := h4.2.1.1 hW
    have hAg := h4.2.2.1 hEW
    exact ⟨hω, hW, hEW, hAg⟩
  · right
    exact hsq

/-- **Unconditional 5-way equivalence at the all-ordinals frontier `e = ε_(φ(2, ω) + ω)`**:
`muVal R e < ω ^ 2 ↔ muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1 ↔ ExactWall e ↔ Agreement R e`. -/
theorem phi_two_omega_plus_omega_five_way_equivalence {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi2Omega + ω)
    (muVal R e < (ω : O) ^ (2 : O) ↔ muVal R e = ω) ∧
    (muVal R e = ω ↔ lhVal e = e * (ω + 1) + 1) ∧
    (lhVal e = e * (ω + 1) + 1 ↔ ExactWall e) ∧
    (ExactWall e ↔ Agreement R e) := by
  dsimp only
  have h4 := phi_two_omega_plus_omega_four_way_equivalence hR
  dsimp only at h4
  refine ⟨?_, h4.1, h4.2.1, h4.2.2⟩
  constructor
  · intro hlt
    rcases phi_two_omega_plus_omega_dichotomy hR with h1 | h2
    · exact h1.1
    · exact absurd h2.1 hlt.ne
  · intro hμ
    rw [hμ]
    conv_lhs => rw [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono (by norm_num)

/-- **Exact anatomy of any least high-`μ` epsilon after `φ(n + 1, t)`** (for EVERY `n ≥ 1` and
EVERY `t < φ(n + 2, 0)`, in particular `t = ω`):
any least epsilon `a ∈ (φ(n + 1, t), φ(n + 2, 0))` with `ω ^ (n + 1) ≤ muVal R a` satisfies:
1. `ε_(φ(n + 1, t) + ω) ≤ a`,
2. `a` is a limit epsilon (`∀ b, a ≠ nextEps b`),
3. `muVal R a = ω ^ (n + 1)`, and
4. `lhVal a = a * ω ^ (n + 1) + a * (n + 1)` (exact zero-tail terminal wall). -/
theorem least_high_mu_after_veblen_any_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {t a : O} (ht : t < forkBase (n + 1))
    (hgt : veblen ((n + 1 : ℕ) : O) t < a)
    (hlt : a < forkBase (n + 1)) (hE : IsEps a)
    (hμge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a)
    (hmin : ∀ β, veblen ((n + 1 : ℕ) : O) t < β → β < a → IsEps β →
      muVal R β < (ω : O) ^ ((n + 1 : ℕ) : O)) :
    ε_ (veblen ((n + 1 : ℕ) : O) t + ω) ≤ a ∧
    (∀ b : O, a ≠ nextEps b) ∧
    muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal a = a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O) := by
  let p := veblen ((n + 1 : ℕ) : O) t
  have h1lt : (1 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast (show 1 < n + 1 by omega)
  have hω_lt : (ω : O) < (ω : O) ^ ((n + 1 : ℕ) : O) := by
    conv_lhs => rw [← Ordinal.opow_one (ω : O)]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono h1lt
  have hHMB : HighMuBounded R n a := by
    refine ⟨p, hgt, fun β hβ hEβ hμβ => ?_⟩
    rcases le_or_gt β p with hle | hgt'
    · exact hle
    · exact absurd hμβ (hmin β hgt' hβ hEβ).not_ge
  have hB := highMuBounded_mu_and_wall_bound hR n hlt hE hHMB
  have hμeq : muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) := le_antisymm hB.1 hμge
  have hW := hB.2.2 hμeq
  have hge_e : ε_ (p + ω) ≤ a := by
    by_contra hlt_e
    push Not at hlt_e
    have hpFix : ε_ p = p := by
      change veblen 1 (veblen ((n + 1 : ℕ) : O) t) = veblen ((n + 1 : ℕ) : O) t
      exact veblen_veblen_of_lt h1lt t
    rw [eps_fixed_add_omega_eq_postEps hpFix] at hlt_e
    obtain ⟨r, rfl⟩ := mem_nextEps_orbit_of_lt_postEps_omega hgt hlt_e hE
    have hpBHO : p < towerID 1 :=
      (veblen_lt_forkBase_succ n ht).trans ((forkBase_lt_gamma0 (n + 1)).trans gamma0_lt_towerID_one)
    have hck := nextEps_iter_agreement_below_BHO hR hpBHO r
    have hpost_r : postEps p (r : O) = nextEps^[r + 1] p := by
      rw [postEps, nextEpsIter_nat_eq_iterate, Function.iterate_succ_apply]
    have hμ_eq : muVal R (nextEps^[r + 1] p) = ω := hpost_r ▸ hck.2.2.2.1
    rw [hμ_eq] at hμge
    exact hω_lt.not_ge hμge
  have hlim : ∀ c : O, a ≠ nextEps c := by
    intro c hac
    have haBHO : a < towerID 1 :=
      hlt.trans ((forkBase_lt_gamma0 (n + 1)).trans gamma0_lt_towerID_one)
    have hcBHO : c < towerID 1 := (hac ▸ lt_nextEps c).trans haBHO
    have hck := nextEps_iter_agreement_below_BHO hR hcBHO 0
    have hμ_next : muVal R (nextEps c) = ω := postEps_zero c ▸ hck.2.2.2.1
    rw [← hac, hμeq] at hμ_next
    exact hω_lt.ne' hμ_next
  exact ⟨hge_e, hlim, hμeq, hW⟩

/-- Specialization of `least_high_mu_after_veblen_any_exact` at `φ(n + 1, ω)` for every `n ≥ 1`. -/
theorem least_high_mu_after_veblen_omega_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {a : O}
    (hgt : veblen ((n + 1 : ℕ) : O) ω < a)
    (hlt : a < forkBase (n + 1)) (hE : IsEps a)
    (hμge : (ω : O) ^ ((n + 1 : ℕ) : O) ≤ muVal R a)
    (hmin : ∀ β, veblen ((n + 1 : ℕ) : O) ω < β → β < a → IsEps β →
      muVal R β < (ω : O) ^ ((n + 1 : ℕ) : O)) :
    ε_ (veblen ((n + 1 : ℕ) : O) ω + ω) ≤ a ∧
    (∀ b : O, a ≠ nextEps b) ∧
    muVal R a = (ω : O) ^ ((n + 1 : ℕ) : O) ∧
    lhVal a = a * (ω : O) ^ ((n + 1 : ℕ) : O) + a * ((n + 1 : ℕ) : O) :=
  least_high_mu_after_veblen_any_exact hR n hn (omega_lt_forkBase_succ n) hgt hlt hE hμge hmin

/-! ### Section 3: Unconditional Repaired-≤-Native Wall Lift to `ε_(φ(2, ω) + ω)` & Finite-Band Anchors -/

private theorem eps_phi2Omega_add_omega_lt_gamma0 : ε_ (phi2Omega + ω) < Γ₀ := by
  have hfix : ε_ phi2Omega = phi2Omega := by
    change veblen 1 (veblen 2 ω) = veblen 2 ω
    exact veblen_veblen_of_lt (by norm_num) ω
  rw [eps_fixed_add_omega_eq_postEps hfix]
  exact (postEps_omega_lt_forkBase_succ 1 (veblen_lt_forkBase_succ 1 (omega_lt_forkBase_succ 1))).trans
    (forkBase_lt_gamma0 2)

/-- **Unconditional lift of transfinite Veblen zero repaired-≤-native walls**:
for EVERY `0 < γ < Γ₀` with `lastExp γ < ε_(φ(2, ω) + ω)`,
`(trackingPair [] (φ(γ, 0))).total ≤ lhVal (φ(γ, 0))`. -/
theorem veblen_zero_repaired_le_native_of_lastExp_lt_eps_phi_two_omega_plus_omega
    {R : Rows} (hR : presents (· ≤ 2) false R) {γ : O} (gp : 0 < γ) (gΓ : γ < Γ₀)
    (hlast : lastExp γ < ε_ (phi2Omega + ω)) :
    (trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0) :=
  veblen_zero_repaired_le_native_of_lastExp hR gp gΓ
    (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR _ hlast).2.ge

/-- **Unconditional repaired-≤-native wall at EVERY Veblen zero anchor `φ(γ, 0)` with
`0 < γ < ε_(φ(2, ω) + ω)`** (lifting `WilkenBridgeTransfiniteLastExpNativeWalls` from
`γ < φ(2, 0)` to `γ < ε_(φ(2, ω) + ω)`). -/
theorem veblen_zero_repaired_le_native_below_eps_phi_two_omega_plus_omega
    {R : Rows} (hR : presents (· ≤ 2) false R) {γ : O} (gp : 0 < γ)
    (hγ : γ < ε_ (phi2Omega + ω)) :
    (trackingPair [] (veblen γ 0)).total ≤ lhVal (veblen γ 0) :=
  veblen_zero_repaired_le_native_of_lastExp_lt_eps_phi_two_omega_plus_omega hR gp
    (hγ.trans eps_phi2Omega_add_omega_lt_gamma0) ((lastExp_le_self γ).trans_lt hγ)

/-- **Unconditional lift of finite-band repaired-≤-native walls from `ε_(φ(2, 1) + ω)` to
`ε_(φ(2, ω) + ω)`**: for every `n ≥ 1` and `t < φ(n + 2, 0)` with `logend t < ε_(φ(2, ω) + ω)`,
`(trackingPair [] (φ(n + 1, t))).total ≤ lhVal (φ(n + 1, t))`. -/
theorem finite_band_repaired_le_native_of_logend_lt_eps_phi_two_omega_plus_omega
    {R : Rows} (hR : presents (· ≤ 2) false R) (n : ℕ) {t : O} (ht : t < forkBase (n + 1))
    (hlog : logend t < ε_ (phi2Omega + ω)) :
    (trackingPair [] (veblen ((n + 1 : ℕ) : O) t)).total ≤
      lhVal (veblen ((n + 1 : ℕ) : O) t) :=
  finite_band_repaired_le_native_of_logend hR n ht
    (exactWall_and_kappa_below_eps_phi_two_omega_plus_omega hR _ hlog).2.ge

/-- **Explicit unconditional transfinite-degree landmark at `φ(φ(n + 1, k), 0)` (`n ≥ 1, k : ℕ`)**:
`(trackingPair [] a).total = a * ω^γ + a * γ + (γ * ω^(n + 1) + γ * (n + 1)) ≤ lhVal a`. -/
theorem phi_at_veblen_nat_zero_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    let m : O := ((n + 1 : ℕ) : O)
    let γ := veblen m (k : O)
    let a := veblen γ 0
    (trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + (γ * (ω : O) ^ m + γ * m) ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let γ := veblen m (k : O)
  have hEγ : IsEps γ := veblen_isEps_nat n (k : O)
  have gp : 0 < γ := (one_lt_of_eps hEγ).pos
  have gΓ : γ < Γ₀ :=
    (veblen_lt_forkBase_succ n ((natCast_lt_omega0 k).trans (omega_lt_forkBase_succ n))).trans
      (forkBase_lt_gamma0 (n + 1))
  have hF := finite_band_nat_full_agreement hR n hn k
  dsimp only at hF
  have hEW : ExactWall γ := hF.2.2.2.1
  have hlh : lhVal γ = γ * (ω : O) ^ m + γ * m := hF.2.2.2.2.1
  have hlast : lastExp γ = γ := lastExp_of_isEps hEγ
  have hW := veblen_zero_repaired_global_wall_exact gp gΓ
  dsimp only at hW
  rw [hlast, ← hEW, hlh] at hW
  refine ⟨hW, veblen_zero_repaired_le_native_of_lastExp hR gp gΓ ?_⟩
  rw [hlast]
  exact hEW.ge

/-- **Explicit unconditional transfinite-degree landmark at `φ(φ(n + 1, ω), 0)` (`n ≥ 1`)**:
`(trackingPair [] a).total = a * ω^γ + a * γ + (γ * ω^(n + 1) + γ * (n + 1) + 1) ≤ lhVal a`. -/
theorem phi_at_veblen_omega_zero_repaired_le_native {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let γ := veblen m ω
    let a := veblen γ 0
    (trackingPair [] a).total = a * (ω : O) ^ γ + a * γ + (γ * (ω : O) ^ m + γ * m + 1) ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let γ := veblen m ω
  have hEγ : IsEps γ := veblen_isEps_nat n ω
  have gp : 0 < γ := (one_lt_of_eps hEγ).pos
  have gΓ : γ < Γ₀ :=
    (veblen_lt_forkBase_succ n (omega_lt_forkBase_succ n)).trans (forkBase_lt_gamma0 (n + 1))
  have hF := finite_band_omega_full_agreement hR n hn
  dsimp only at hF
  have hEW : ExactWall γ := hF.2.2.2.1
  have hlh : lhVal γ = γ * (ω : O) ^ m + γ * m + 1 := hF.2.2.2.2.1
  have hlast : lastExp γ = γ := lastExp_of_isEps hEγ
  have hW := veblen_zero_repaired_global_wall_exact gp gΓ
  dsimp only at hW
  rw [hlast, ← hEW, hlh] at hW
  refine ⟨hW, veblen_zero_repaired_le_native_of_lastExp hR gp gΓ ?_⟩
  rw [hlast]
  exact hEW.ge

/-! ### Section 4: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def n3 : NONote := NONote.ofNat 3
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2p : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nW2p2 : NONote := nW2p + n2
private def nW3p : NONote := NONote.oadd n3 1 0 ONote.NFBelow.zero
private def nW3p3 : NONote := nW3p + n3
private def nWW : NONote := NONote.oadd nW 1 0 ONote.NFBelow.zero
private def nWW1 : NONote := nWW + nW1

theorem r1calc_omega_wall :
    endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

theorem r1calc_omega_sq_wall :
    endpoint nW2p.val = nW2p2.val ∧ intervalCheck nW2p nW2p2 = true := by decide

theorem r1calc_omega_cube_wall :
    endpoint nW3p.val = nW3p3.val ∧ intervalCheck nW3p nW3p3 = true := by decide

theorem r1calc_omega_pow_omega_wall :
    endpoint nWW.val = nWW1.val ∧ intervalCheck nWW nWW1 = true := by decide

end R1CalculatorChecks

#print axioms postEps_omega_highMuBounded
#print axioms postEps_omega_mu_and_wall_bound
#print axioms veblen_any_add_omega_mu_and_wall_bound
#print axioms phi_two_any_add_omega_dichotomy
#print axioms veblen_omega_plus_omega_mu_and_wall_bound
#print axioms phi_two_omega_plus_omega_dichotomy
#print axioms phi_two_omega_plus_omega_five_way_equivalence
#print axioms least_high_mu_after_veblen_any_exact
#print axioms least_high_mu_after_veblen_omega_exact
#print axioms veblen_zero_repaired_le_native_of_lastExp_lt_eps_phi_two_omega_plus_omega
#print axioms veblen_zero_repaired_le_native_below_eps_phi_two_omega_plus_omega
#print axioms finite_band_repaired_le_native_of_logend_lt_eps_phi_two_omega_plus_omega
#print axioms phi_at_veblen_nat_zero_repaired_le_native
#print axioms phi_at_veblen_omega_zero_repaired_le_native
#print axioms r1calc_omega_wall
#print axioms r1calc_omega_sq_wall
#print axioms r1calc_omega_cube_wall
#print axioms r1calc_omega_pow_omega_wall

end
end LogicUnity.CrossRepo.WilkenBridgeOmegaFrontierBarrier
