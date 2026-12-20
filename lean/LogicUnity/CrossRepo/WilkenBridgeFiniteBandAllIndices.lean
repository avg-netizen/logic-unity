import LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu
import LogicUnity.CrossRepo.WilkenBridgePhiOneExactWalls
import LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls
import R1Calculator

/-!
# WILKEN-BRIDGE: Unconditional `κ`/`μ`/`ν`/`lh2` Agreement and Full `logend` Native Wall
Lower Bounds Across All Finite Veblen Bands `φ(n + 1, α) < φ(n + 2, ω)` (`n ≥ 1`)

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Exact `κ`/`μ`/`ν`/`lh2` agreement across every `φ(n + 1, α) < φ(n + 2, ω)` (`Section 2`):**
   - `finite_band_mu_eq_power_below_next_omega`: for every `n ≥ 1` and every `α : O` with
     `a := φ(n + 1, α) < φ(n + 2, ω)` and `a ∉ Set.range (veblen (n + 2))`,
     `muVal R a = ω ^ (n + 1) = muBase 1 a`, `kappaVal R a = fixedOps.kappa [] a = a`,
     `∀ ξ ≤ ω ^ (n + 1), nuVal R a ξ = fixedOps.nu [a] ξ`, and
     `lh2 R (nuVal R a (muVal R a)) = a * ω ^ (n + 1) + a * (n + 1)`.
   - `finite_band_mu_eq_power_below_next_base`: specialization to every `t < φ(n + 2, 0)`
     (where `φ(n + 1, t) ∉ Set.range (veblen (n + 2))` holds automatically).
   - `bandSameMu_finite_below_next_base`: discharges `BandSameMu R (n + 1) t` unconditionally
     for every `n ≥ 1` and every `t < φ(n + 2, 0)`.

2. **Full `logend` native wall lower bounds & sharp `ExactWall` / `Agreement` equivalences (`Section 3`):**
   - `finite_band_exact_wall_iff_upper_of_logend`: for every `n ≥ 1`, `t < φ(n + 2, 0)` with
     `ExactWall (logend t)`, `ExactWall (φ(n + 1, t)) ↔ Agreement R (φ(n + 1, t)) ↔
     lhVal (φ(n + 1, t)) ≤ φ(n + 1, t) * ω^(n + 1) + φ(n + 1, t) * (n + 1) + lhVal (logend t)`.
   - `finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega`: unconditional
     `(trackingPair [] (φ(n + 1, t))).total ≤ lhVal (φ(n + 1, t))` for every `n ≥ 1` and
     `t < φ(n + 2, 0)` with `logend t < ε_(φ(2, 1) + ω)`.
   - `finite_band_repaired_le_native_of_logend_veblen_nat` and
     `finite_band_repaired_le_native_of_logend_veblen_omega`: unconditional
     `(trackingPair [] (φ(n + 1, t))).total ≤ lhVal (φ(n + 1, t))` whenever `logend t = φ(k + 1, m)`
     or `logend t = φ(k + 1, ω)` (`k ≥ 1, m : ℕ`).

3. **Concrete landmarks above `φ(2, ω)` (`Section 4`):**
   - `phi_finite_omega_pow_nat_summary`: exact `κ`/`μ`/`ν`/`lh2`, `logend` native lower bound,
     and `(trackingPair [] a).total ≤ lhVal a` at every `φ(n + 1, ω ^ k)` (`n ≥ 1, k ≥ 1`).
   - `phi_finite_omega_pow_omega_summary`: same at `φ(n + 1, ω ^ ω)` (`n ≥ 1`).
   - `phi_finite_eps0_summary`: same at `φ(n + 1, ε₀)` (`n ≥ 1`).
   - `phi_finite_at_phi_two_nat_summary` and `phi_finite_at_phi_two_omega_summary`: same at
     `φ(n + 1, φ(2, k))` (`n ≥ 1, k : ℕ`) and `φ(n + 1, φ(2, ω))` (`n ≥ 1`).

4. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeFiniteBandAllIndices

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenHeight
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  isVeblenFixAddNat veblenShift)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge
  all_eps_below_gamma0_repaired_global_wall shifted_veblen_all_gamma_bridge)
open WilkenBridgeFiniteVeblenNativeWalls (veblen_lt_forkBase_succ
  finite_band_repaired_wall_logend finite_band_native_wall_lower
  finite_band_repaired_le_native_of_logend)
open WilkenBridgeNestedForkGapMu (native_mu_lt_power_between_nat_succ
  finite_band_nat_full_agreement finite_band_omega_full_agreement)
open WilkenBridgePhiOneExactWalls (exactWall_and_kappa_below_eps_phi_two_one_plus_omega)
open WilkenBridgeTransfiniteLastExpNativeWalls (BandSameMu terminal_lh2_exact_of_mu)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Basic Ordinal Helpers -/

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_nat (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) := by
  have hp : (0 : O) < ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.succ_pos n
  exact (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt hp t)

private theorem omega_lt_forkBase_succ (n : ℕ) : (ω : O) < forkBase (n + 1) := by
  have E : IsEps (forkBase (n + 1)) := veblen_isEps_nat (n + 1) 0
  exact (omega0_le_of_opow_self E).lt_of_ne fun heq => by
    have h1 : (ω : O) ^ (ω : O) = ω := by
      have := E; rw [← heq] at this; exact this
    exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne
      (by simpa only [opow_one] using h1.symm)

private theorem veblen_nat_omega_lt_gamma0 (n : ℕ) :
    veblen ((n + 1 : ℕ) : O) ω < Γ₀ :=
  (veblen_lt_forkBase_succ n (omega_lt_forkBase_succ n)).trans (forkBase_lt_gamma0 (n + 1))

private theorem exists_nat_bracket_of_lt_veblen_omega (n : ℕ) {β : O}
    (hge : forkBase n ≤ β) (hhi : β < veblen ((n + 1 : ℕ) : O) ω) :
    ∃ k : ℕ, veblen ((n + 1 : ℕ) : O) (k : O) ≤ β ∧
      β < veblen ((n + 1 : ℕ) : O) ((k + 1 : ℕ) : O) := by
  have hex : ∃ k : ℕ, β < veblen ((n + 1 : ℕ) : O) (k : O) := by
    rw [(isNormal_veblen ((n + 1 : ℕ) : O)).apply_of_isSuccLimit isSuccLimit_omega0,
      Ordinal.lt_iSup_iff] at hhi
    obtain ⟨⟨x, hx⟩, hbx⟩ := hhi
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hx
    exact ⟨k, hbx⟩
  let m := Nat.find hex
  have hm : β < veblen ((n + 1 : ℕ) : O) (m : O) := Nat.find_spec hex
  cases hm0 : m with
  | zero =>
    rw [hm0, Nat.cast_zero] at hm
    exact absurd hge hm.not_ge
  | succ k =>
    have hmin : ¬ (β < veblen ((n + 1 : ℕ) : O) (k : O)) :=
      Nat.find_min hex (by omega)
    exact ⟨k, not_lt.1 hmin, hm0 ▸ hm⟩

private theorem opow_nat_lt_veblen_nat (n : ℕ) (t : O) :
    (ω : O) ^ ((n + 1 : ℕ) : O) < veblen ((n + 1 : ℕ) : O) t := by
  have E : IsEps (veblen ((n + 1 : ℕ) : O) t) := veblen_isEps_nat n t
  have h1 : ((n + 1 : ℕ) : O) < veblen ((n + 1 : ℕ) : O) t :=
    (natCast_lt_omega0 (n + 1)).trans_le (omega0_le_of_opow_self E)
  exact ((isNormal_opow one_lt_omega0).strictMono h1).trans_eq E

/-! ### Section 2: Unconditional `κ`/`μ`/`ν`/`lh2` Agreement Across `φ(n + 1, α) < φ(n + 2, ω)` -/

/-- **Unconditional exact `κ`/`μ`/`ν`/`lh2` agreement for EVERY `a = φ(n + 1, α) < φ(n + 2, ω)`
outside `Set.range (veblen (n + 2))` (`n ≥ 1`)**:
combines `native_mu_ge_veblen_below_A` (lower bound `ω^(n + 1) ≤ muVal R a`) with
`WilkenBridgeNestedForkGapMu.native_mu_lt_power_between_nat_succ` at level `n + 1`
(upper bound `muVal R a < ω^(n + 2)`). -/
theorem finite_band_mu_eq_power_below_next_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {α : O}
    (hhi : veblen ((n + 1 : ℕ) : O) α < veblen ((n + 2 : ℕ) : O) ω)
    (hnf : veblen ((n + 1 : ℕ) : O) α ∉ Set.range (veblen ((n + 2 : ℕ) : O))) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m α
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let m' : O := ((n + 2 : ℕ) : O)
  let a := veblen m α
  have ep : IsEps a := veblen_isEps_nat n α
  have aΓ : a < Γ₀ := hhi.trans (veblen_nat_omega_lt_gamma0 (n + 1))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have mp : (0 : O) < m := by
    change (0 : O) < ((n + 1 : ℕ) : O)
    exact_mod_cast Nat.succ_pos n
  have mΓ : m < Γ₀ := (natCast_lt_omega0 _).trans omega0_lt_gamma0_local
  have hμ_ge : (ω : O) ^ m ≤ muVal R a :=
    native_mu_ge_veblen_below_A hR m mp α aA
  have hμ_lt : muVal R a < (ω : O) ^ m' := by
    rcases lt_or_ge a (forkBase (n + 1)) with hlt | hge
    · exact native_mu_lt_power_below_forkBase hR ep (n + 1) hlt
    · obtain ⟨k, hlo, hhi_k⟩ := exists_nat_bracket_of_lt_veblen_omega (n + 1) hge hhi
      rcases hlo.eq_or_lt with heq | hstrict
      · exact absurd ⟨(k : O), heq⟩ hnf
      · exact native_mu_lt_power_between_nat_succ hR (n + 1) (by omega) k hstrict hhi_k ep
  obtain ⟨η, _, hη⟩ := muVal_exists_opow hR aA ep
  have hη_ge : m ≤ η := (opow_le_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_ge)
  have hη_lt : η < m' := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_lt)
  have hm'_eq : m' = m + 1 := by
    dsimp only [m, m']
    norm_cast
  have hη_eq : η = m := le_antisymm (Order.lt_add_one_iff.1 (hm'_eq ▸ hη_lt)) hη_ge
  have hμ_eq : muVal R a = (ω : O) ^ m := by rw [hη, hη_eq]
  -- Match with `muBase 1 a` via `wilken_mu_at_shifted_veblen`: since `a ∉ range (veblen m')`,
  -- `veblen m α ≠ α`, so `α` lies in `Set.range (veblenShift m)`.
  have hnotfix : veblen m α ≠ α := by
    intro hfix
    have hmem : α ∈ Set.range (deriv (veblen m)) :=
      (Ordinal.mem_range_deriv (isNormal_veblen m)).2 hfix
    obtain ⟨ξ, hξ⟩ := hmem
    have hderiv : deriv (veblen m) ξ = veblen m' ξ := by
      rw [hm'_eq, veblen_add_one]
    exact hnf ⟨ξ, by rw [← hderiv, hξ]; exact hfix.symm⟩
  have hex_shift : ∃ s : O, veblenShift m s = α := by
    by_cases h : isVeblenFixAddNat m α
    · obtain ⟨ξ, hfix, k, rfl⟩ := h
      cases k with
      | zero =>
        simp only [Nat.cast_zero, add_zero] at hnotfix
        exact absurd hfix hnotfix
      | succ k =>
        refine ⟨ξ + (k : O), ?_⟩
        unfold veblenShift
        rw [if_pos ⟨ξ, hfix, k, rfl⟩, Nat.cast_succ, add_assoc]
    · refine ⟨α, ?_⟩
      unfold veblenShift
      rw [if_neg h]
  obtain ⟨s, hs⟩ := hex_shift
  have aΓ' : veblen m (veblenShift m s) < Γ₀ := hs.symm ▸ aΓ
  have hμW_eq : muBase 1 a = (ω : O) ^ m := by
    have h := (shifted_veblen_all_gamma_bridge hR mp mΓ aΓ').2.2.1
    simpa only [a, hs] using h
  have hNu : ∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ := fun ξ hξ =>
    hbridge.2.2.2.2.1 ξ (hμW_eq.symm ▸ hξ)
  have hsmall : (ω : O) ^ m < a := opow_nat_lt_veblen_nat n α
  have hlh2 := terminal_lh2_exact_of_mu hR aA ep mp hμ_eq hsmall
  have hka : kappaVal R a = a := hbridge.1.trans hbridge.2.1
  rw [hka] at hlh2
  exact ⟨hbridge.1, hbridge.2.1, hμ_eq, hμ_eq.trans hμW_eq.symm, hNu, hlh2⟩

/-- Specialization to every `t < φ(n + 2, 0)` (`n ≥ 1`): `φ(n + 1, t) < φ(n + 2, 0)` is
automatically outside `Set.range (veblen (n + 2))`. -/
theorem finite_band_mu_eq_power_below_next_base {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {t : O} (ht : t < forkBase (n + 1)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m := by
  have hlt : veblen ((n + 1 : ℕ) : O) t < forkBase (n + 1) := veblen_lt_forkBase_succ n ht
  have hhi : veblen ((n + 1 : ℕ) : O) t < veblen ((n + 2 : ℕ) : O) ω :=
    hlt.trans (veblen_right_strictMono _ omega0_pos)
  have hnf : veblen ((n + 1 : ℕ) : O) t ∉ Set.range (veblen ((n + 2 : ℕ) : O)) := by
    rintro ⟨ξ, hξ⟩
    have hle : forkBase (n + 1) ≤ veblen ((n + 2 : ℕ) : O) ξ :=
      (isNormal_veblen _).monotone zero_le
    exact hlt.not_ge (hξ ▸ hle)
  exact finite_band_mu_eq_power_below_next_omega hR n hn hhi hnf

/-- **Unconditional `BandSameMu R (n + 1) t` for every `n ≥ 1` and every `t < φ(n + 2, 0)`**. -/
theorem bandSameMu_finite_below_next_base {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {t : O} (ht : t < forkBase (n + 1)) :
    BandSameMu R ((n + 1 : ℕ) : O) t := fun _ hs =>
  (finite_band_mu_eq_power_below_next_base hR n hn (hs.trans_lt ht)).2.2.1

/-! ### Section 3: Full `logend` Native Wall Lower Bounds & Sharp `ExactWall`/`Agreement` Equivalence -/

/-- **Sharp `ExactWall` / `Agreement` reduction across every finite Veblen band `φ(n + 1, t) < φ(n + 2, 0)`**:
whenever `ExactWall (logend t)` holds, BOTH `ExactWall a` and full 5-way `Agreement R a` are
equivalent to the single native upper bound `lhVal a ≤ a * ω^(n + 1) + a * (n + 1) + lhVal (logend t)`. -/
theorem finite_band_exact_wall_iff_upper_of_logend {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) {t : O} (ht : t < forkBase (n + 1))
    (hLog : ExactWall (logend t)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    a * (ω : O) ^ m + a * m + lhVal (logend t) ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (ExactWall a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t)) ∧
    (Agreement R a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t)) := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let a := veblen m t
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hlow := finite_band_native_wall_lower hR n ht
  have hrep := finite_band_repaired_wall_logend n ht
  dsimp only at hlow hrep
  have hrep_eq : (trackingPair [] a).total = a * (ω : O) ^ m + a * m + lhVal (logend t) := by
    rw [hrep, ← hLog]
  have hreple : (trackingPair [] a).total ≤ lhVal a := hrep_eq ▸ hlow
  have hWiff : ExactWall a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t) := by
    unfold ExactWall
    rw [hrep_eq]
    exact ⟨fun h => h.le, fun h => le_antisymm h hlow⟩
  have hAiff : Agreement R a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t) := by
    constructor
    · intro hA; exact hWiff.1 hA.2.2.2
    · intro hle
      exact ⟨hmu.1, hmu.2.2.2.1, fun ξ hξ => hmu.2.2.2.2.1 ξ (hmu.2.2.1 ▸ hξ), hWiff.2 hle⟩
  exact ⟨hlow, hreple, hWiff, hAiff⟩

/-- Unconditional repaired `≤` native wall and sharp `Agreement` equivalence for every `n ≥ 1`
and `t < φ(n + 2, 0)` whose `logend t < ε_(φ(2, 1) + ω)`. -/
theorem finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) (hn : 1 ≤ n) {t : O} (ht : t < forkBase (n + 1))
    (hlog : logend t < ε_ (veblen 2 1 + ω)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    a * (ω : O) ^ m + a * m + lhVal (logend t) ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (Agreement R a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t)) := by
  have hWlog : ExactWall (logend t) :=
    (exactWall_and_kappa_below_eps_phi_two_one_plus_omega hR (logend t) hlog).2
  have h := finite_band_exact_wall_iff_upper_of_logend hR n hn ht hWlog
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Unconditional repaired `≤` native wall and sharp `Agreement` equivalence whenever
`logend t = φ(k + 1, j)` (`k ≥ 1, j : ℕ`). -/
theorem finite_band_repaired_le_native_of_logend_veblen_nat {R : Rows}
    (hR : presents (· ≤ 2) false R) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (j : ℕ)
    {t : O} (ht : t < forkBase (n + 1))
    (hlog : logend t = veblen ((k + 1 : ℕ) : O) (j : O)) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    a * (ω : O) ^ m + a * m + lhVal (logend t) ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (Agreement R a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t)) := by
  have hWlog : ExactWall (logend t) := by
    rw [hlog]
    exact (finite_band_nat_full_agreement hR k hk j).2.2.2.1
  have h := finite_band_exact_wall_iff_upper_of_logend hR n hn ht hWlog
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- Unconditional repaired `≤` native wall and sharp `Agreement` equivalence whenever
`logend t = φ(k + 1, ω)` (`k ≥ 1`). -/
theorem finite_band_repaired_le_native_of_logend_veblen_omega {R : Rows}
    (hR : presents (· ≤ 2) false R) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {t : O} (ht : t < forkBase (n + 1))
    (hlog : logend t = veblen ((k + 1 : ℕ) : O) ω) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m t
    a * (ω : O) ^ m + a * m + lhVal (logend t) ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a ∧
    (Agreement R a ↔ lhVal a ≤ a * (ω : O) ^ m + a * m + lhVal (logend t)) := by
  have hWlog : ExactWall (logend t) := by
    rw [hlog]
    exact (finite_band_omega_full_agreement hR k hk).2.2.2.1
  have h := finite_band_exact_wall_iff_upper_of_logend hR n hn ht hWlog
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ### Section 4: Concrete Multi-Level Landmarks Above `φ(2, ω)` -/

private theorem logend_opow_self {γ : O} (_hγ : γ ≠ 0) : logend ((ω : O) ^ γ) = γ := by
  have hp : (ω : O) ^ γ ≠ 0 := (opow_pos γ omega0_pos).ne'
  have hsp : IsLastSplit 0 ((ω : O) ^ γ) ((ω : O) ^ γ) :=
    ⟨(zero_add _).symm, isPrincipal_add_omega0_opow γ, hp, dvd_zero _⟩
  unfold logend
  rw [if_neg hp, lastSplit_eq hsp]
  exact log_opow one_lt_omega0 γ

private theorem logend_of_isEps {e : O} (he : IsEps e) : logend e = e := by
  have hne : e ≠ 0 := (one_lt_of_eps he).pos.ne'
  conv_lhs => rw [← he]
  exact logend_opow_self hne

private theorem eps0_isEps : IsEps ε₀ := by
  simpa only [show ((0 + 1 : ℕ) : O) = 1 by norm_num] using veblen_isEps_nat 0 0

private theorem eps0_lt_forkBase_succ (n : ℕ) : ε₀ < forkBase (n + 1) := by
  have h1 : (1 : O) < ((n + 2 : ℕ) : O) := by exact_mod_cast (show 1 < n + 2 by omega)
  have h0 : ε₀ = veblen 1 0 := rfl
  rw [h0]
  have hle : veblen 1 0 < veblen ((n + 2 : ℕ) : O) 0 := by
    have hfix : veblen 1 (veblen ((n + 2 : ℕ) : O) 0) = veblen ((n + 2 : ℕ) : O) 0 :=
      veblen_veblen_of_lt h1 0
    have hpos : (0 : O) < veblen ((n + 2 : ℕ) : O) 0 := (one_lt_of_eps (veblen_isEps_nat (n + 1) 0)).pos
    exact (veblen_right_strictMono 1 hpos).trans_eq hfix
  exact hle

private theorem omega_pow_nat_lt_eps0 (k : ℕ) : (ω : O) ^ (k : O) < ε₀ := by
  have E : IsEps ε₀ := eps0_isEps
  exact ((isNormal_opow one_lt_omega0).strictMono
    ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self E))).trans_eq E

private theorem omega_pow_omega_lt_eps0 : (ω : O) ^ (ω : O) < ε₀ := by
  have E : IsEps ε₀ := eps0_isEps
  have hω : (ω : O) < ε₀ := by
    exact (omega0_le_of_opow_self E).lt_of_ne fun heq => by
      have h1 : (ω : O) ^ (ω : O) = ω := by
        have := E; rw [← heq] at this; exact this
      exact ((isNormal_opow one_lt_omega0).strictMono one_lt_omega0).ne
        (by simpa only [opow_one] using h1.symm)
  exact ((isNormal_opow one_lt_omega0).strictMono hω).trans_eq E

private theorem eps0_lt_eps_phi_two_one_omega : ε₀ < ε_ (veblen 2 1 + ω) := by
  have h0 : ε₀ = ε_ 0 := rfl
  rw [h0]
  exact veblen_right_strictMono 1 (omega0_pos.trans_le le_add_self)

/-- Concrete unconditional summary at `a = φ(n + 1, ω ^ k)` (`n ≥ 1, k ≥ 1`). -/
theorem phi_finite_omega_pow_nat_summary {R : Rows} (hR : presents (· ≤ 2) false R)
    (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m ((ω : O) ^ (k : O))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    a * (ω : O) ^ m + a * m + (k : O) ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let m : O := ((n + 1 : ℕ) : O)
  let t : O := (ω : O) ^ (k : O)
  have ht : t < forkBase (n + 1) := (omega_pow_nat_lt_eps0 k).trans (eps0_lt_forkBase_succ n)
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hk0 : (k : O) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hlog : logend t = (k : O) := logend_opow_self hk0
  have hlog_lt : logend t < ε_ (veblen 2 1 + ω) := by
    rw [hlog]
    exact ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self eps0_isEps)).trans
      eps0_lt_eps_phi_two_one_omega
  have hw := finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega hR n hn ht hlog_lt
  have hklh : (k : O) ≤ lhVal (k : O) := by
    have hkA : (k : O) < A :=
      ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self eps0_isEps)).trans
        ((eps0_lt_forkBase_succ 0).trans ((forkBase_lt_gamma0 1).trans RnGammaZero.gamma0_lt_canonicalAnswer))
    exact (le_kappaVal hR hkA).trans (kappaVal_le_lhVal hR hkA)
  refine ⟨hmu.1, hmu.2.2.1, hmu.2.2.2.1, hmu.2.2.2.2.1, hmu.2.2.2.2.2, ?_, hw.2.1⟩
  have h1 := hw.1
  rw [hlog] at h1
  exact (add_le_add_right hklh _).trans h1

/-- Concrete unconditional summary at `a = φ(n + 1, ω ^ ω)` (`n ≥ 1`). -/
theorem phi_finite_omega_pow_omega_summary {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m ((ω : O) ^ (ω : O))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    a * (ω : O) ^ m + a * m + lhVal ω ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let t : O := (ω : O) ^ (ω : O)
  have ht : t < forkBase (n + 1) := omega_pow_omega_lt_eps0.trans (eps0_lt_forkBase_succ n)
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hlog : logend t = ω := logend_opow_self omega0_ne_zero
  have hlog_lt : logend t < ε_ (veblen 2 1 + ω) := by
    rw [hlog]
    exact (omega0_le_of_opow_self eps0_isEps).trans_lt eps0_lt_eps_phi_two_one_omega
  have hw := finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega hR n hn ht hlog_lt
  refine ⟨hmu.1, hmu.2.2.1, hmu.2.2.2.1, hmu.2.2.2.2.1, hmu.2.2.2.2.2, ?_, hw.2.1⟩
  simpa only [hlog] using hw.1

/-- Concrete unconditional summary at `a = φ(n + 1, ε₀)` (`n ≥ 1`). -/
theorem phi_finite_eps0_summary {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let a := veblen m ε₀
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    a * (ω : O) ^ m + a * m + lhVal ε₀ ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  have ht : ε₀ < forkBase (n + 1) := eps0_lt_forkBase_succ n
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hlog : logend ε₀ = ε₀ := logend_of_isEps eps0_isEps
  have hlog_lt : logend ε₀ < ε_ (veblen 2 1 + ω) := by
    rw [hlog]; exact eps0_lt_eps_phi_two_one_omega
  have hw := finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega hR n hn ht hlog_lt
  refine ⟨hmu.1, hmu.2.2.1, hmu.2.2.2.1, hmu.2.2.2.2.1, hmu.2.2.2.2.2, ?_, hw.2.1⟩
  simpa only [hlog] using hw.1

/-- Concrete unconditional summary at `a = φ(n + 1, φ(2, k))` (`n ≥ 1, k : ℕ`). -/
theorem phi_finite_at_phi_two_nat_summary {R : Rows} (hR : presents (· ≤ 2) false R)
    (n k : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let t := veblen 2 (k : O)
    let a := veblen m t
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    a * (ω : O) ^ m + a * m + lhVal t ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let t := veblen 2 (k : O)
  have ht2 : t < forkBase 2 :=
    veblen_lt_forkBase_succ 1 ((natCast_lt_omega0 k).trans (omega_lt_forkBase_succ 1))
  have ht : t < forkBase (n + 1) := by
    have hle : forkBase 2 ≤ forkBase (n + 1) := by
      have h2 : (3 : O) ≤ ((n + 2 : ℕ) : O) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
      exact veblen_left_monotone (0 : O) h2
    exact ht2.trans_le hle
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hlog : logend t = t := logend_of_isEps (veblen_isEps_nat 1 (k : O))
  have hw := finite_band_repaired_le_native_of_logend_veblen_nat hR n 1 hn le_rfl k ht
    (by simpa [t] using hlog)
  refine ⟨hmu.1, hmu.2.2.1, hmu.2.2.2.1, hmu.2.2.2.2.1, hmu.2.2.2.2.2, ?_, hw.2.1⟩
  simpa only [hlog] using hw.1

/-- Concrete unconditional summary at `a = φ(n + 1, φ(2, ω))` (`n ≥ 1`). -/
theorem phi_finite_at_phi_two_omega_summary {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let m : O := ((n + 1 : ℕ) : O)
    let t := veblen 2 ω
    let a := veblen m t
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = (ω : O) ^ m ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ (ω : O) ^ m, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ m + a * m ∧
    a * (ω : O) ^ m + a * m + lhVal t ≤ lhVal a ∧
    (trackingPair [] a).total ≤ lhVal a := by
  dsimp only
  let t := veblen 2 ω
  have ht2 : t < forkBase 2 := veblen_lt_forkBase_succ 1 (omega_lt_forkBase_succ 1)
  have ht : t < forkBase (n + 1) := by
    have hle : forkBase 2 ≤ forkBase (n + 1) := by
      have h2 : (3 : O) ≤ ((n + 2 : ℕ) : O) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
      exact veblen_left_monotone (0 : O) h2
    exact ht2.trans_le hle
  have hmu := finite_band_mu_eq_power_below_next_base hR n hn ht
  have hlog : logend t = t := logend_of_isEps (veblen_isEps_nat 1 ω)
  have hw := finite_band_repaired_le_native_of_logend_veblen_omega hR n 1 hn le_rfl ht
    (by simpa [t] using hlog)
  refine ⟨hmu.1, hmu.2.2.1, hmu.2.2.2.1, hmu.2.2.2.2.1, hmu.2.2.2.2.2, ?_, hw.2.1⟩
  simpa only [hlog] using hw.1

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaSq : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 .zero, by decide⟩
private def nOmegaSqEnd : NONote := ⟨.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero), by decide⟩
private def nOmegaCube : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 .zero, by decide⟩
private def nOmegaCubeEnd : NONote := ⟨.oadd (.oadd .zero 3 .zero) 1 (.oadd .zero 3 .zero), by decide⟩
private def nOmegaPowOmega : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 .zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote :=
  ⟨.oadd (.oadd (.oadd .zero 1 .zero) 1 .zero) 1 (.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero)), by decide⟩

theorem r1calc_one_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_two_endpoint : endpoint nTwo.val = nTwo.val := by decide
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_omegaSq_endpoint : endpoint nOmegaSq.val = nOmegaSqEnd.val := by decide
theorem r1calc_omegaSq_interval : intervalCheck nOmegaSq nOmegaSqEnd = true := by decide
theorem r1calc_omegaCube_endpoint : endpoint nOmegaCube.val = nOmegaCubeEnd.val := by decide
theorem r1calc_omegaCube_interval : intervalCheck nOmegaCube nOmegaCubeEnd = true := by decide
theorem r1calc_omegaPowOmega_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_omegaPowOmega_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end R1CalculatorChecks

#print axioms finite_band_mu_eq_power_below_next_omega
#print axioms finite_band_mu_eq_power_below_next_base
#print axioms bandSameMu_finite_below_next_base
#print axioms finite_band_exact_wall_iff_upper_of_logend
#print axioms finite_band_repaired_le_native_of_logend_lt_phi_two_one_omega
#print axioms finite_band_repaired_le_native_of_logend_veblen_nat
#print axioms finite_band_repaired_le_native_of_logend_veblen_omega
#print axioms phi_finite_omega_pow_nat_summary
#print axioms phi_finite_omega_pow_omega_summary
#print axioms phi_finite_eps0_summary
#print axioms phi_finite_at_phi_two_nat_summary
#print axioms phi_finite_at_phi_two_omega_summary
#print axioms r1calc_omegaSq_endpoint
#print axioms r1calc_omegaCube_endpoint
#print axioms r1calc_omegaPowOmega_endpoint

end
end LogicUnity.CrossRepo.WilkenBridgeFiniteBandAllIndices
