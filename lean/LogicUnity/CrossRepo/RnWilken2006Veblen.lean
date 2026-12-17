import LogicUnity.CrossRepo.RnAdditiveComponents
import Proofs.Dec8.IV6SquareBoundary

/-!
# RnWilken2006Veblen: Wilken (2006) §3 Exact Additive `R₁⁺` Veblen, `logend`/`d`, and `Γ` Characterization, Slip Corrections, and Higher `R_n⁺` (`n ≥ 1`) Transfer

Formalizes **Wilken (2006)** (*The Bachmann–Howard structure in terms of `Σ₁`-elementarity*,
Archive for Mathematical Logic 45, 807–829), §3 unconditionally in Lean (zero `sorry`, zero
`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`), unifying the split
`Proofs.Dec8` (`IV6*`) finite-multiple and transfinite-scale results into Wilken's exact published
formulations, correcting the omitted `α > 1` guard in Corollary 3.10 (and Corollary 4.17), and
transferring all results below `μ = epsilonIntersectionMin` to every higher additive presentation
`R_n⁺` (`presents (· ≤ n) true R`, `n ≥ 1`):

1. **Wilken (2006) Definitions 3.7 & 3.8 (`logend` and `d`)**:
   - `logend`: `logend 0 = 0`, and for `α > 0`, `logend α = sSup {v | ω ^ v ∣ α}` (equivalently
     the last exponent in Cantor normal form). Agrees identically with `Proofs.Dec8.powerTail`.
   - `d`: `d α = logend (log ω α)` if `α = ω ^ (log ω α)` (additively principal and positive),
     else `0`. Agrees identically with `Proofs.Dec8.scaleTail`.
   - Exact characterizations: `le_logend_iff_opow_dvd`, `logend_le_self`, `logend_of_epsilon`,
     `d_of_omega0_opow`, `d_eq_zero_of_not_principal`, `d_le_self`, `nonEpsilonCap_eq_add_d`.

2. **Wilken (2006) Theorem 3.5 & Corollary 3.6**:
   - `wilken2006_thm_3_5_mul`: for all `α` and `0 < ξ < α`,
     `Q 1 α (α + ξ) ↔ ∃ β ≠ 0, α = ω ^ (ω ^ ξ * β)`.
   - `wilken2006_thm_3_5_logend`: for all `α` and `0 < ξ < α`,
     `Q 1 α (α + ξ) ↔ ∃ α', α = ω ^ α' ∧ ξ ≤ logend α'`.
   - `wilken2006_thm_3_5_d`: for all `α` and `0 < ξ < α`, `Q 1 α (α + ξ) ↔ ξ ≤ d α`.
   - `addR1_isLh_add_d_of_nonEpsilon`: for every non-epsilon `α` (`ω ^ α ≠ α`),
     `IsLh (Q 1) α (α + d α)`.
   - `wilken2006_cor_3_6`: for all `α > 0`, `Q 1 α (α * 2) ↔ (ω : O) ^ α = α`, plus explicit
     counterexample `wilken2006_cor_3_6_zero_counterexample` at `α = 0`.

3. **Wilken (2006) Theorem 3.9 (Full Unified Statement & Exact Veblen `lh₁`)**:
   - `wilken2006_thm_3_9_range`: for all `ξ > 0` and `α > ξ`,
     `Q 1 α (α * (1 + ξ)) ↔ α ∈ Set.range (Ordinal.veblen ξ)`.
   - `wilken2006_thm_3_9_full`: for all `ξ, ζ` with `ξ ≠ 0 ∨ ζ ≠ 0`, and all `α > ξ` with `ζ ≤ α`,
     `Q 1 α (α * (1 + ξ) + d ξ + ζ) ↔ ∃ η, α = Ordinal.veblen ξ η ∧ ζ ≤ logend η`.
   - `addR1_isLh_veblen_of_index_lt`: for `ξ > 0` and `α = Ordinal.veblen ξ η` with `ξ < α` and
     `η < α`, `IsLh (Q 1) α (α * (1 + ξ) + d ξ + logend η)`.

4. **Wilken (2006) Corollary 3.10 (Corrected) & Corollary 4.17 Slip Counterexamples**:
   - `wilken2006_cor_3_10_corrected`: for all `α > 1`,
     `Q 1 α (α ^ (2 : O)) ↔ α ∈ Set.range Ordinal.gamma` (and `↔ Ordinal.veblen α 0 = α`),
     with no prior epsilon assumption on `α`.
   - `wilken2006_cor_3_10_counterexample_zero`, `wilken2006_cor_3_10_counterexample_one`:
     refute Wilken's printed omission of `α > 1` in Cor 3.10 (`0 ≤₁ 0²`, `1 ≤₁ 1²`).
   - `wilken2006_cor_4_17_counterexamples`: refutes Wilken's printed omission of `α > 1` in Cor 4.17
     (`0 ≤₁ 0^ω`, `1 ≤₁ 1^ω`, `1 ≤₁ 1^1`, whereas `¬ 0 ≤₁ 0^0`).

5. **Unconditional Transfer to All Higher Additive `R_n⁺` (`n ≥ 1`) Below `μ = epsilonIntersectionMin`**:
   - `mu_mem_range_gamma` & `mu_isPrincipal_mul`: `μ` is a `Γ`-number and multiplicatively principal.
   - `additive_Rn_agreement_le_mu`: for all `n ≥ 1`, `presents (· ≤ n) true R`, and `y ≤ μ`,
     `R 1 x y ↔ canon (· ≤ 1) true 1 x y`.
   - `additive_Rn_wilken2006_thm_3_5`, `additive_Rn_wilken2006_cor_3_6`,
     `additive_Rn_wilken2006_thm_3_9_full`, `additive_Rn_wilken2006_cor_3_10`,
     `additive_Rn_isLh_add_d_of_lt_mu`, `additive_Rn_isLh_veblen_of_lt_mu`:
     complete transfer of §3 to every `R_n⁺` (`n ≥ 1`) for all `α < μ`.

6. **Concrete `< ε₀` Verification via `R1Calculator.endpoint` / `intervalCheck` (`by decide`)**:
   Compares pure `R₁` (`endpoint`) against additive `R₁⁺` (`α + d α`) at `ω`, `ω²`, `ω^ω`,
   `ω^(ω²)`, and `ω^(ω^ω)`.
-/

namespace LogicUnity.CrossRepo.RnWilken2006Veblen

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo.RnKappaIndex (IsLh)
open LogicUnity.CrossRepo.RnAdditiveComponents
  (rowOne_laws addR1_isLh_nonEpsilonCap addR1_mu_reaches
   additive_rowOne_eq_of_zero_or_not_principal)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev Q1 : Rows := canon (· ≤ 1) true
private theorem hQ1 : presents (· ≤ 1) true Q1 := presents_canon _ _
private noncomputable abbrev μ : O := epsilonIntersectionMin

/-! ### 1. Wilken (2006) Definitions 3.7 & 3.8 (`logend` and `d`) -/

/-- **Wilken (2006) Definition 3.7 (`logend`)**: `logend 0 = 0`, and for `α > 0`, `logend α` is the
largest exponent `v` with `ω ^ v ∣ α` (the last exponent in Cantor normal form). -/
noncomputable def logend (α : O) : O :=
  if α = 0 then 0 else trailingPower α

/-- **Wilken (2006) Definition 3.8 (`d`)**: `d α = logend (log ω α)` if `α = ω ^ (log ω α)`
(i.e. `α` is a positive additively principal ordinal), and `0` otherwise. -/
noncomputable def d (α : O) : O :=
  if α = (ω : O) ^ Ordinal.log ω α then logend (Ordinal.log ω α) else 0

theorem logend_eq_powerTail (α : O) : logend α = powerTail α := rfl

theorem d_eq_scaleTail (α : O) : d α = scaleTail α := rfl

@[simp] theorem logend_zero : logend 0 = 0 := if_pos rfl

@[simp] theorem d_zero : d 0 = 0 := by
  unfold d
  rw [if_neg]
  exact (opow_pos _ omega0_pos).ne

@[simp] theorem d_one : d 1 = 0 := by
  unfold d
  have hlog : Ordinal.log ω (1 : O) = 0 := Ordinal.log_one_right ω
  simp [hlog]

theorem logend_le_self (α : O) : logend α ≤ α := by
  unfold logend
  split
  · exact zero_le
  · rename_i h
    exact trailingPower_le (pos_of_ne_zero h)

theorem d_le_self (α : O) : d α ≤ α :=
  d_eq_scaleTail α ▸ scaleTail_le α

/-- Exact divisibility characterization of `logend` for positive ordinals. -/
theorem le_logend_iff_opow_dvd {α : O} (hα : 0 < α) (ζ : O) :
    ζ ≤ logend α ↔ (ω : O) ^ ζ ∣ α := by
  unfold logend
  rw [if_neg hα.ne']
  exact (powOmega_dvd_trailingPower_iff hα ζ).symm

/-- Exact divisibility characterization of `logend` for all ordinals when `ζ > 0`. -/
theorem le_logend_iff_of_pos {α ζ : O} (hζ : 0 < ζ) :
    ζ ≤ logend α ↔ (ω : O) ^ ζ ∣ α ∧ 0 < α := by
  by_cases hα : α = 0
  · subst hα
    simp [hζ.not_ge]
  · have hpos : 0 < α := pos_of_ne_zero hα
    rw [le_logend_iff_opow_dvd hpos, and_iff_left hpos]

/-- Exact divisibility characterization of `logend` for all ordinals `α, ζ`. -/
theorem le_logend_iff (α ζ : O) :
    ζ ≤ logend α ↔ (ω : O) ^ ζ ∣ α ∧ (0 < ζ → 0 < α) := by
  rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ ζ) with rfl | hζ
  · simp
  · rw [le_logend_iff_of_pos hζ]
    exact ⟨fun ⟨hd, hp⟩ => ⟨hd, fun _ => hp⟩, fun ⟨hd, hp⟩ => ⟨hd, hp hζ⟩⟩

/-- For `α > 0`, `ζ ≤ logend α ↔ ∃ β ≠ 0, α = ω ^ ζ * β`. -/
theorem le_logend_iff_exists_mul {α : O} (hα : 0 < α) (ζ : O) :
    ζ ≤ logend α ↔ ∃ β : O, β ≠ 0 ∧ α = (ω : O) ^ ζ * β := by
  rw [le_logend_iff_opow_dvd hα]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨β, ?_, rfl⟩
    intro h0
    subst h0
    simp at hα
  · rintro ⟨β, _, rfl⟩
    exact ⟨β, rfl⟩

/-- Every epsilon number satisfies `logend α = α`. -/
theorem logend_of_epsilon {α : O} (hε : (ω : O) ^ α = α) : logend α = α := by
  have hpos : 0 < α := epsilon_pos hε
  apply le_antisymm (logend_le_self α)
  rw [le_logend_iff_opow_dvd hpos, hε]

/-- `d (ω ^ u) = logend u` for all `u`. -/
theorem d_of_omega0_opow (u : O) : d ((ω : O) ^ u) = logend u := by
  simp [d, Ordinal.log_opow one_lt_omega0]

/-- `d α = 0` whenever `α` is not additively principal. -/
theorem d_eq_zero_of_not_principal {α : O} (hnp : ¬ IsPrincipal (· + ·) α) : d α = 0 := by
  unfold d
  rw [if_neg]
  intro heq
  exact hnp (heq ▸ isPrincipal_add_omega0_opow _)

/-- `d α = α` for every epsilon number `α`. -/
theorem d_of_epsilon {α : O} (hε : (ω : O) ^ α = α) : d α = α := by
  conv_lhs => rw [← hε]
  rw [d_of_omega0_opow, logend_of_epsilon hε]

/-- `d α = 0` for every finite ordinal `α < ω`. -/
theorem d_of_lt_omega0 {α : O} (hα : α < ω) : d α = 0 := by
  unfold d
  have hlog : Ordinal.log ω α = 0 := Ordinal.log_eq_zero hα
  simp [hlog]

/-- `nonEpsilonCap α = α + d α` for every ordinal `α` (not just non-epsilon). -/
theorem nonEpsilonCap_eq_add_d (α : O) : nonEpsilonCap α = α + d α := by
  unfold nonEpsilonCap
  split
  · rename_i h
    have hspec := h.choose_spec
    have hEq : α = (ω : O) ^ h.choose := hspec.2
    have hu : 0 < h.choose := hspec.1
    congr 1
    conv_rhs => rw [hEq]
    rw [d_of_omega0_opow, logend, if_neg hu.ne']
  · rename_i h
    suffices hd0 : d α = 0 by rw [hd0, add_zero]
    unfold d
    split
    · rename_i heq
      by_cases hlog : Ordinal.log ω α = 0
      · rw [hlog, logend_zero]
      · exfalso
        exact h ⟨Ordinal.log ω α, pos_of_ne_zero hlog, heq⟩
    · rfl

/-- Helper: `1 + ξ = ξ` for `ω ≤ ξ`. -/
private theorem one_add_eq_self_of_omega0_le {ξ : O} (hξ : ω ≤ ξ) : (1 : O) + ξ = ξ := by
  have hsub : (1 : O) + ω = ω := by simp
  calc (1 : O) + ξ = (1 : O) + (ω + (ξ - ω)) := by rw [Ordinal.add_sub_cancel_of_le hξ]
    _ = ((1 : O) + ω) + (ξ - ω) := by rw [add_assoc]
    _ = ω + (ξ - ω) := by rw [hsub]
    _ = ξ := Ordinal.add_sub_cancel_of_le hξ

/-- Helper: if `ω ^ α = α` and `β < α`, then `β + α = α`. -/
private theorem add_eq_right_of_lt_epsilon {α β : O} (hε : (ω : O) ^ α = α) (hβα : β < α) :
    β + α = α := by
  have hp : IsPrincipal (· + ·) α := hε ▸ isPrincipal_add_omega0_opow α
  exact Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hp β hβα

/-! ### 2. Wilken (2006) Theorem 3.5 & Corollary 3.6 -/

/-- **Wilken (2006) Corollary 3.6**: For all `α > 0`, `α ≤₁ α · 2 ↔ ω ^ α = α` in additive `R₁⁺`. -/
theorem wilken2006_cor_3_6 {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O} (hα : 0 < α) :
    Q 1 α (α * 2) ↔ (ω : O) ^ α = α := by
  have h2 : α * (2 : O) = α + α := by
    rw [← one_add_one_eq_two, mul_add, mul_one]
  rw [h2]
  exact rowOne_double_iff hQ hα

/-- Explicit counterexample showing `α > 0` is essential in Wilken (2006) Corollary 3.6. -/
theorem wilken2006_cor_3_6_zero_counterexample {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    Q 1 0 ((0 : O) * 2) ∧ (ω : O) ^ (0 : O) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simpa using row_reflexive hQ one_pos le_rfl (0 : O)
  · simp

/-- **Wilken (2006) Theorem 3.5 (`d` form)**: For all `α` and all `ξ ∈ (0, α)`,
`α ≤₁ α + ξ ↔ ξ ≤ d α` in additive `R₁⁺`. -/
theorem wilken2006_thm_3_5_d {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α ξ : O} (_hξ0 : 0 < ξ) (hξα : ξ < α) :
    Q 1 α (α + ξ) ↔ ξ ≤ d α := by
  by_cases hε : (ω : O) ^ α = α
  · rw [d_of_epsilon hε]
    refine ⟨fun _ => hξα.le, fun _ => ?_⟩
    have hdouble : Q 1 α (α + α) := (rowOne_double_iff hQ (epsilon_pos hε)).mpr hε
    exact rowOne_between hQ le_rfl le_self_add
      ((Ordinal.isNormal_add_right α).monotone hξα.le) hdouble
  · rw [rowOne_iff_nonEpsilonCap hQ hε, nonEpsilonCap_eq_add_d α, and_iff_right le_self_add]
    exact (Ordinal.isNormal_add_right α).strictMono.le_iff_le

/-- **Wilken (2006) Theorem 3.5 (`logend` form)**: For all `α` and all `ξ ∈ (0, α)`,
`α ≤₁ α + ξ ↔ ∃ α', α = ω ^ α' ∧ ξ ≤ logend α'` in additive `R₁⁺`. -/
theorem wilken2006_thm_3_5_logend {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α ξ : O} (hξ0 : 0 < ξ) (hξα : ξ < α) :
    Q 1 α (α + ξ) ↔ ∃ α' : O, α = (ω : O) ^ α' ∧ ξ ≤ logend α' := by
  rw [wilken2006_thm_3_5_d hQ hξ0 hξα]
  constructor
  · intro hd
    have hd_pos : 0 < d α := hξ0.trans_le hd
    unfold d at hd hd_pos
    split at hd
    · rename_i heq
      exact ⟨Ordinal.log ω α, heq, hd⟩
    · rename_i hne
      rw [if_neg hne] at hd_pos
      exact (lt_irrefl (0 : O) hd_pos).elim
  · rintro ⟨α', rfl, hlog⟩
    rwa [d_of_omega0_opow]

/-- **Wilken (2006) Theorem 3.5 (original multiplicative form)**: For all `α` and all `ξ ∈ (0, α)`,
`α ≤₁ α + ξ ↔ ∃ β ≠ 0, α = ω ^ (ω ^ ξ * β)` in additive `R₁⁺`. -/
theorem wilken2006_thm_3_5_mul {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α ξ : O} (hξ0 : 0 < ξ) (hξα : ξ < α) :
    Q 1 α (α + ξ) ↔ ∃ β : O, β ≠ 0 ∧ α = (ω : O) ^ ((ω : O) ^ ξ * β) := by
  rw [wilken2006_thm_3_5_logend hQ hξ0 hξα]
  constructor
  · rintro ⟨α', rfl, hlog⟩
    have hα'_pos : 0 < α' := ((le_logend_iff_of_pos hξ0).mp hlog).2
    obtain ⟨β, hβ, rfl⟩ := (le_logend_iff_exists_mul hα'_pos ξ).mp hlog
    exact ⟨β, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨(ω : O) ^ ξ * β, rfl, ?_⟩
    have hmul_pos : 0 < (ω : O) ^ ξ * β :=
      pos_of_ne_zero (mul_ne_zero (opow_pos _ omega0_pos).ne' hβ)
    exact (le_logend_iff_exists_mul hmul_pos ξ).mpr ⟨β, hβ, rfl⟩

/-- Exact `lh₁` formula for every non-epsilon ordinal `α` in additive `R₁⁺`:
`IsLh (Q 1) α (α + d α)`. -/
theorem addR1_isLh_add_d_of_nonEpsilon {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α : O} (hne : (ω : O) ^ α ≠ α) : IsLh (Q 1) α (α + d α) := by
  rw [← nonEpsilonCap_eq_add_d α]
  exact addR1_isLh_nonEpsilonCap hQ hne

/-! ### 3. Wilken (2006) Theorem 3.9 (Full Unified Form & Exact Veblen `lh₁`) -/

/-- **Wilken (2006) Theorem 3.9 (first part, range characterization)**:
For every `ξ > 0` and every `α > ξ`, `α ≤₁ α · (1 + ξ) ↔ α ∈ Set.range (Ordinal.veblen ξ)`. -/
theorem wilken2006_thm_3_9_range {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {ξ α : O} (hξ : 0 < ξ) (hξα : ξ < α) :
    Q 1 α (α * (1 + ξ)) ↔ α ∈ Set.range (Ordinal.veblen ξ) := by
  by_cases hfin : ξ < ω
  · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hfin
    have hk : k ≠ 0 := by rintro rfl; simp at hξ
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h1ξ : (1 : O) + ((n + 1 : ℕ) : O) = ((n + 2 : ℕ) : O) := by
      norm_cast; omega
    have hveb : Ordinal.veblen ((n + 1 : ℕ) : O) = finiteReachEnum n := by
      rw [finiteReachEnum_eq_veblen n, Nat.cast_succ]
    rw [h1ξ, hveb, finiteReachEnum_range hQ n]
    change Q 1 α (α * ((n + 2 : ℕ) : O)) ↔ 0 < α ∧ Q 1 α (α * ((n + 2 : ℕ) : O))
    exact (and_iff_right (hξ.trans hξα)).symm
  · have hωξ : ω ≤ ξ := le_of_not_gt hfin
    rw [one_add_eq_self_of_omega0_le hωξ]
    exact rowOne_veblen_internal_iff hQ ξ hωξ hξα.le

/-- Helper: for `α = veblen ξ η` with `ξ > 0` and `α > ξ`, `Q 1 α (α * (1 + ξ) + d ξ + ζ)`
is equivalent to `ζ ≤ logend η` whenever `ζ < α`. -/
private theorem wilken2006_thm_3_9_lt_aux {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {ξ η ζ : O} (hξ : 0 < ξ) (hξα : ξ < Ordinal.veblen ξ η) (hζα : ζ < Ordinal.veblen ξ η) :
    Q 1 (Ordinal.veblen ξ η) (Ordinal.veblen ξ η * (1 + ξ) + d ξ + ζ) ↔ ζ ≤ logend η := by
  by_cases hfin : ξ < ω
  · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hfin
    have hk : k ≠ 0 := by rintro rfl; simp at hξ
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h1ξ : (1 : O) + ((n + 1 : ℕ) : O) = ((n + 2 : ℕ) : O) := by
      norm_cast; omega
    have hd0 : d ((n + 1 : ℕ) : O) = 0 := d_of_lt_omega0 hfin
    have hveb : Ordinal.veblen ((n + 1 : ℕ) : O) = finiteReachEnum n := by
      rw [finiteReachEnum_eq_veblen n, Nat.cast_succ]
    rw [h1ξ, hd0, add_zero, hveb]
    rw [hveb] at hζα
    rw [finite_multiple_tail_iff hQ n (finiteReachEnum_normal n) (finiteReachEnum_range hQ n) ζ η hζα]
    exact (le_logend_iff η ζ).symm
  · have hωξ : ω ≤ ξ := le_of_not_gt hfin
    rw [one_add_eq_self_of_omega0_le hωξ, d_eq_scaleTail ξ]
    rw [veblen_internal_shifted_tail_iff hQ hωξ η ζ hξα hζα]
    exact (le_logend_iff η ζ).symm

/-- **Wilken (2006) Theorem 3.9 (full unified statement)**:
For all `ξ, ζ : O` not both `0`, and all `α > ξ` with `ζ ≤ α`:
`α ≤₁ α · (1 + ξ) + d(ξ) + ζ ↔ ∃ η, α = φ_ξ(η) ∧ ζ ≤ logend(η)`. -/
theorem wilken2006_thm_3_9_full {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {ξ ζ α : O} (hne : ξ ≠ 0 ∨ ζ ≠ 0) (hξα : ξ < α) (hζα : ζ ≤ α) :
    Q 1 α (α * (1 + ξ) + d ξ + ζ) ↔ ∃ η : O, α = Ordinal.veblen ξ η ∧ ζ ≤ logend η := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hζpos : 0 < ζ := pos_of_ne_zero (hne.resolve_left (not_not.mpr rfl))
    simp only [add_zero, mul_one, d_zero, Ordinal.veblen_zero]
    rcases lt_or_eq_of_le hζα with hζlt | hζeq
    · exact wilken2006_thm_3_5_logend hQ hζpos hζlt
    · -- Case `ξ = 0, ζ = α > 0`: reduces to Corollary 3.6
      subst hζeq
      rw [rowOne_double_iff hQ hζpos]
      constructor
      · intro hε
        exact ⟨ζ, hε.symm, (logend_of_epsilon hε).ge⟩
      · rintro ⟨η, hζη, hlog⟩
        have hηζ : η ≤ ζ := hζη ▸ right_le_opow η one_lt_omega0
        have hζη' : ζ ≤ η := hlog.trans (logend_le_self η)
        have heq : η = ζ := le_antisymm hηζ hζη'
        rw [heq] at hζη
        exact hζη.symm
  · have hξpos : 0 < ξ := pos_of_ne_zero hξ0
    have hαpos : 0 < α := hξpos.trans hξα
    have h1ξpos : 0 < (1 : O) + ξ := zero_lt_one.trans_le le_self_add
    have hα_le_mul : α ≤ α * (1 + ξ) := scale_anchor_le hαpos h1ξpos
    rcases lt_or_eq_of_le hζα with hζlt | hζeq
    · -- Case `ξ > 0, ζ < α`
      constructor
      · intro hreach
        have hmul : Q 1 α (α * (1 + ξ)) :=
          rowOne_between hQ le_rfl hα_le_mul (le_self_add.trans le_self_add) hreach
        obtain ⟨η, rfl⟩ := (wilken2006_thm_3_9_range hQ hξpos hξα).mp hmul
        exact ⟨η, rfl, (wilken2006_thm_3_9_lt_aux hQ hξpos hξα hζlt).mp hreach⟩
      · rintro ⟨η, rfl, hlog⟩
        exact (wilken2006_thm_3_9_lt_aux hQ hξpos hξα hζlt).mpr hlog
    · -- Case `ξ > 0, ζ = α`: reduces to `α ∈ Set.range (veblen (ξ + 1))`
      rw [hζeq]
      constructor
      · intro hreach
        have hmul : Q 1 α (α * (1 + ξ)) :=
          rowOne_between hQ le_rfl hα_le_mul (le_self_add.trans le_self_add) hreach
        obtain ⟨η, hαη⟩ := (wilken2006_thm_3_9_range hQ hξpos hξα).mp hmul
        have hε : (ω : O) ^ α = α := hαη ▸ epsilon_of_veblen_index hξpos η
        have hdlt : d ξ < α := (d_le_self ξ).trans_lt hξα
        have htarget : α * (1 + ξ) + d ξ + α = α * (1 + (ξ + 1)) := by
          rw [add_assoc, add_eq_right_of_lt_epsilon hε hdlt, ← add_assoc, mul_add, mul_add,
            mul_one, mul_add, mul_one]
        rw [htarget] at hreach
        have hξ1lt : ξ + 1 < α :=
          (epsilon_is_limit hε).isSuccPrelimit.succ_lt hξα
        have hξ1pos : 0 < ξ + 1 := zero_le.trans_lt (lt_add_of_pos_right ξ zero_lt_one)
        have hmem : α ∈ Set.range (Ordinal.veblen (ξ + 1)) :=
          (wilken2006_thm_3_9_range hQ hξ1pos hξ1lt).mp hreach
        rw [Ordinal.veblen_add_one, Ordinal.mem_range_deriv (Ordinal.isNormal_veblen ξ)] at hmem
        exact ⟨α, hmem.symm, (logend_of_epsilon hε).ge⟩
      · rintro ⟨η, hαη, hlog⟩
        have hηα : η ≤ α := hαη ▸ (Ordinal.isNormal_veblen ξ).strictMono.le_apply
        have hαη' : α ≤ η := hlog.trans (logend_le_self η)
        have heq : η = α := le_antisymm hηα hαη'
        rw [heq] at hαη
        have hε : (ω : O) ^ α = α := hαη ▸ epsilon_of_veblen_index hξpos α
        have hmem : α ∈ Set.range (Ordinal.veblen (ξ + 1)) := by
          rw [Ordinal.veblen_add_one, Ordinal.mem_range_deriv (Ordinal.isNormal_veblen ξ)]
          exact hαη.symm
        have hξ1lt : ξ + 1 < α :=
          (epsilon_is_limit hε).isSuccPrelimit.succ_lt hξα
        have hξ1pos : 0 < ξ + 1 := zero_le.trans_lt (lt_add_of_pos_right ξ zero_lt_one)
        have hreach : Q 1 α (α * (1 + (ξ + 1))) :=
          (wilken2006_thm_3_9_range hQ hξ1pos hξ1lt).mpr hmem
        have hdlt : d ξ < α := (d_le_self ξ).trans_lt hξα
        have htarget : α * (1 + ξ) + d ξ + α = α * (1 + (ξ + 1)) := by
          rw [add_assoc, add_eq_right_of_lt_epsilon hε hdlt, ← add_assoc, mul_add, mul_add,
            mul_one, mul_add, mul_one]
        rwa [htarget]

/-- Exact `lh₁` formula for every non-fixed-point Veblen ordinal `α = φ_ξ(η)` (`ξ > 0`,
`ξ < α`, `η < α`) in additive `R₁⁺`: `IsLh (Q 1) α (α * (1 + ξ) + d ξ + logend η)`. -/
theorem addR1_isLh_veblen_of_index_lt {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {ξ η : O} (hξ : 0 < ξ) (hξα : ξ < Ordinal.veblen ξ η) (hηα : η < Ordinal.veblen ξ η) :
    IsLh (Q 1) (Ordinal.veblen ξ η)
      (Ordinal.veblen ξ η * (1 + ξ) + d ξ + logend η) := by
  let α := Ordinal.veblen ξ η
  have hε : (ω : O) ^ α = α := epsilon_of_veblen_index hξ η
  have hαpos : 0 < α := epsilon_pos hε
  have hlog_lt : logend η < α := (logend_le_self η).trans_lt hηα
  have hreach : Q 1 α (α * (1 + ξ) + d ξ + logend η) :=
    (wilken2006_thm_3_9_lt_aux hQ hξ hξα hlog_lt).mpr le_rfl
  refine ⟨hreach, fun y hy => ?_⟩
  by_contra hgt
  have hlt : α * (1 + ξ) + d ξ + logend η < y := lt_of_not_ge hgt
  have hsucc_lt : Order.succ (logend η) < α :=
    (epsilon_is_limit hε).isSuccPrelimit.succ_lt hlog_lt
  have hbase_le : α ≤ α * (1 + ξ) + d ξ + Order.succ (logend η) :=
    (scale_anchor_le hαpos (zero_lt_one.trans_le le_self_add)).trans
      (le_self_add.trans le_self_add)
  have hsucc_le_y : α * (1 + ξ) + d ξ + Order.succ (logend η) ≤ y := by
    have : Order.succ (α * (1 + ξ) + d ξ + logend η) ≤ y := Order.succ_le_of_lt hlt
    simpa only [Order.succ_eq_add_one, add_assoc] using this
  have hbad : Q 1 α (α * (1 + ξ) + d ξ + Order.succ (logend η)) :=
    rowOne_between hQ le_rfl hbase_le hsucc_le_y hy
  have hle := (wilken2006_thm_3_9_lt_aux hQ hξ hξα hsucc_lt).mp hbad
  exact (Order.lt_succ (logend η)).not_ge hle

/-! ### 4. Wilken (2006) Corollary 3.10 (Corrected) & Corollary 4.17 Counterexamples -/

/-- **Wilken (2006) Corollary 3.10 (corrected with `α > 1`)**:
For all `α > 1`, `α ≤₁ α² ↔ α ∈ Set.range Ordinal.gamma` (equivalently `Ordinal.veblen α 0 = α`),
with no prior epsilon assumption on `α`. -/
theorem wilken2006_cor_3_10_corrected {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α : O} (hα : 1 < α) :
    Q 1 α (α ^ (2 : O)) ↔ α ∈ Set.range Ordinal.gamma := by
  have hsq : α ^ (2 : O) = α * α := by
    rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
  rw [hsq]
  constructor
  · intro hreach
    have h2 : (2 : O) ≤ α := by
      simpa only [Order.succ_eq_add_one, one_add_one_eq_two] using Order.succ_le_of_lt hα
    have hαpos : 0 < α := zero_lt_one.trans hα
    have hdouble : Q 1 α (α * 2) :=
      rowOne_between hQ le_rfl (scale_anchor_le hαpos (by exact_mod_cast (by decide : (0 : ℕ) < 2)))
        ((Ordinal.isNormal_mul_right hαpos).monotone h2) hreach
    have hε : (ω : O) ^ α = α := (wilken2006_cor_3_6 hQ hαpos).mp hdouble
    exact (rowOne_square_iff_gamma hQ hε).mp hreach
  · intro hγ
    have hfix : Ordinal.veblen α 0 = α := Ordinal.mem_range_gamma.mp hγ
    have hε : (ω : O) ^ α = α := hfix ▸ epsilon_of_veblen_index (zero_lt_one.trans hα) 0
    exact (rowOne_square_iff_gamma hQ hε).mpr hγ

/-- Equivalent `veblen α 0 = α` form of Wilken (2006) Corollary 3.10 (corrected). -/
theorem wilken2006_cor_3_10_veblen {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α : O} (hα : 1 < α) :
    Q 1 α (α ^ (2 : O)) ↔ Ordinal.veblen α 0 = α :=
  (wilken2006_cor_3_10_corrected hQ hα).trans Ordinal.mem_range_gamma

/-- **Refutation of Wilken (2006) Corollary 3.10 as printed (at `α = 0`)**:
Wilken prints "For all `α` we have `α ≤₁ α²` iff `α` is a gamma number", omitting `α > 1`.
At `α = 0`, `0 ≤₁ 0²` holds by reflexivity while `0 ∉ Set.range Ordinal.gamma`. -/
theorem wilken2006_cor_3_10_counterexample_zero {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    Q 1 0 ((0 : O) ^ (2 : O)) ∧ (0 : O) ∉ Set.range Ordinal.gamma := by
  refine ⟨?_, ?_⟩
  · have h0 : (0 : O) ^ (2 : O) = 0 := Ordinal.zero_opow (by exact_mod_cast (by decide : (2 : ℕ) ≠ 0))
    rw [h0]
    exact row_reflexive hQ one_pos le_rfl 0
  · rw [Ordinal.mem_range_gamma, Ordinal.veblen_zero]
    dsimp
    rw [Ordinal.opow_zero]
    exact one_ne_zero

/-- **Refutation of Wilken (2006) Corollary 3.10 as printed (at `α = 1`)**:
At `α = 1`, `1 ≤₁ 1²` holds by reflexivity while `1 ∉ Set.range Ordinal.gamma`. -/
theorem wilken2006_cor_3_10_counterexample_one {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    Q 1 1 ((1 : O) ^ (2 : O)) ∧ (1 : O) ∉ Set.range Ordinal.gamma := by
  refine ⟨?_, ?_⟩
  · rw [Ordinal.one_opow]
    exact row_reflexive hQ one_pos le_rfl 1
  · rw [Ordinal.mem_range_gamma]
    exact (Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)).ne'

/-- **Refutation of Wilken (2006) Corollary 4.17 as printed (omitted `α > 1` guard)**:
Wilken prints "The Small Veblen number `ϑ(Ω^ω)` is the least ordinal `α` such that `α ≤₁ α^ω`"
and "The Big Veblen number `ϑ(Ω^Ω)` is the least ordinal `α` such that `α ≤₁ α^α`".
In fact `0 ≤₁ 0^ω`, `1 ≤₁ 1^ω`, and `1 ≤₁ 1^1` hold trivially by reflexivity (while `¬ 0 ≤₁ 0^0`
since `0^0 = 1 > 0`). -/
theorem wilken2006_cor_4_17_counterexamples {Q : Rows} (hQ : presents (· ≤ 1) true Q) :
    Q 1 0 ((0 : O) ^ ω) ∧ Q 1 1 ((1 : O) ^ ω) ∧ Q 1 1 ((1 : O) ^ (1 : O)) ∧
      ¬ Q 1 0 ((0 : O) ^ (0 : O)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Ordinal.zero_opow omega0_ne_zero]
    exact row_reflexive hQ one_pos le_rfl 0
  · rw [Ordinal.one_opow]
    exact row_reflexive hQ one_pos le_rfl 1
  · rw [Ordinal.opow_one]
    exact row_reflexive hQ one_pos le_rfl 1
  · rw [Ordinal.opow_zero]
    intro h01
    exact zero_ne_one (additive_rowOne_eq_of_zero_or_not_principal hQ le_rfl (Or.inl rfl) h01).symm

/-! ### 5. Unconditional Transfer to All Higher Additive `R_n⁺` (`n ≥ 1`) Below `μ` -/

/-- `μ = epsilonIntersectionMin` is a `Γ`-number (`μ ∈ Set.range Ordinal.gamma`). -/
theorem mu_mem_range_gamma : μ ∈ Set.range Ordinal.gamma := by
  have hε : (ω : O) ^ μ = μ :=
    (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have h1μ : (1 : O) < μ := one_lt_omega0.trans (omega_lt_of_epsilon hε)
  have hle : μ ≤ μ ^ (2 : O) := by
    rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
    exact scale_anchor_le (epsilon_pos hε) (epsilon_pos hε)
  exact (wilken2006_cor_3_10_corrected hQ1 h1μ).mp (addR1_mu_reaches hQ1 hle)

/-- `μ = epsilonIntersectionMin` is multiplicatively principal (`IsPrincipal (· * ·) μ`),
so `α < μ` and `β < μ` imply `α * β < μ` (and `α + β < μ`, `α ^ 2 < μ`). -/
theorem mu_isPrincipal_mul : IsPrincipal (· * ·) μ := by
  have hε : (ω : O) ^ μ = μ :=
    (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have hμ_pos : 0 < μ := epsilon_pos hε
  have hμ_lim : Order.IsSuccLimit μ := epsilon_is_limit hε
  intro a b ha hb
  have hmax : max a b < μ := max_lt ha hb
  have hadd : max a b + max a b < μ :=
    (hε ▸ isPrincipal_add_omega0_opow μ : IsPrincipal (· + ·) μ) hmax hmax
  have hab_le : a * b ≤ (ω : O) ^ (max a b + max a b) := by
    have ha_le : a ≤ (ω : O) ^ (max a b) :=
      (right_le_opow a one_lt_omega0).trans
        ((Ordinal.isNormal_opow one_lt_omega0).monotone (le_max_left a b))
    have hb_le : b ≤ (ω : O) ^ (max a b) :=
      (right_le_opow b one_lt_omega0).trans
        ((Ordinal.isNormal_opow one_lt_omega0).monotone (le_max_right a b))
    rw [Ordinal.opow_add]
    exact mul_le_mul' ha_le hb_le
  exact hab_le.trans_lt (by
    rw [← hε]
    exact (Ordinal.isNormal_opow one_lt_omega0).strictMono hadd)

/-- In every higher additive presentation `R_n⁺` (`presents (· ≤ n) true R`, `n ≥ 1`),
`R 1` agrees with `Q1 1 = canon (· ≤ 1) true 1` at every target `y ≤ μ`. -/
theorem additive_Rn_agreement_le_mu {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {y : O} (hy : y ≤ μ) (x : O) :
    R 1 x y ↔ Q1 1 x y :=
  iv6_epsilon_conservation hR (Nat.zero_le n) hn hQ1 ((iv6_exact_remaining μ).mpr rfl)
    ((hy.trans (nextEpsLevel_isLeast hQ1 μ 0).1.2.le).trans (Order.le_succ _)) x

/-- **Wilken (2006) Theorem 3.5 in every `R_n⁺` (`n ≥ 1`) for all `α < μ`**. -/
theorem additive_Rn_wilken2006_thm_3_5 {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {α ξ : O} (hαμ : α < μ) (hξ0 : 0 < ξ) (hξα : ξ < α) :
    (R 1 α (α + ξ) ↔ ξ ≤ d α) ∧
    (R 1 α (α + ξ) ↔ ∃ α' : O, α = (ω : O) ^ α' ∧ ξ ≤ logend α') ∧
    (R 1 α (α + ξ) ↔ ∃ β : O, β ≠ 0 ∧ α = (ω : O) ^ ((ω : O) ^ ξ * β)) := by
  have hε : (ω : O) ^ μ = μ := (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have htarget : α + ξ < μ :=
    (hε ▸ isPrincipal_add_omega0_opow μ : IsPrincipal (· + ·) μ) hαμ (hξα.trans hαμ)
  rw [additive_Rn_agreement_le_mu hR hn htarget.le α]
  exact ⟨wilken2006_thm_3_5_d hQ1 hξ0 hξα,
         wilken2006_thm_3_5_logend hQ1 hξ0 hξα,
         wilken2006_thm_3_5_mul hQ1 hξ0 hξα⟩

/-- **Wilken (2006) Corollary 3.6 in every `R_n⁺` (`n ≥ 1`) for all `0 < α < μ`**. -/
theorem additive_Rn_wilken2006_cor_3_6 {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {α : O} (hα0 : 0 < α) (hαμ : α < μ) :
    R 1 α (α * 2) ↔ (ω : O) ^ α = α := by
  have hε : (ω : O) ^ μ = μ := (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have h2lt : (2 : O) < μ :=
    (Ordinal.natCast_lt_omega0 2).trans (omega_lt_of_epsilon hε)
  have htarget : α * 2 < μ := mu_isPrincipal_mul hαμ h2lt
  rw [additive_Rn_agreement_le_mu hR hn htarget.le α]
  exact wilken2006_cor_3_6 hQ1 hα0

/-- **Wilken (2006) Theorem 3.9 (full) in every `R_n⁺` (`n ≥ 1`) for all `α < μ`**. -/
theorem additive_Rn_wilken2006_thm_3_9_full {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {ξ ζ α : O} (hαμ : α < μ) (hne : ξ ≠ 0 ∨ ζ ≠ 0) (hξα : ξ < α) (hζα : ζ ≤ α) :
    R 1 α (α * (1 + ξ) + d ξ + ζ) ↔ ∃ η : O, α = Ordinal.veblen ξ η ∧ ζ ≤ logend η := by
  have hε : (ω : O) ^ μ = μ := (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have hadd : IsPrincipal (· + ·) μ := hε ▸ isPrincipal_add_omega0_opow μ
  have h1μ : (1 : O) < μ := one_lt_omega0.trans (omega_lt_of_epsilon hε)
  have h1ξμ : (1 : O) + ξ < μ := hadd h1μ (hξα.trans hαμ)
  have hmulμ : α * (1 + ξ) < μ := mu_isPrincipal_mul hαμ h1ξμ
  have hdμ : d ξ < μ := (d_le_self ξ).trans_lt (hξα.trans hαμ)
  have hζμ : ζ < μ := hζα.trans_lt hαμ
  have htarget : α * (1 + ξ) + d ξ + ζ < μ := hadd (hadd hmulμ hdμ) hζμ
  rw [additive_Rn_agreement_le_mu hR hn htarget.le α]
  exact wilken2006_thm_3_9_full hQ1 hne hξα hζα

/-- **Wilken (2006) Corollary 3.10 (corrected) in every `R_n⁺` (`n ≥ 1`) for all `1 < α < μ`**. -/
theorem additive_Rn_wilken2006_cor_3_10 {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {α : O} (hα1 : 1 < α) (hαμ : α < μ) :
    R 1 α (α ^ (2 : O)) ↔ α ∈ Set.range Ordinal.gamma := by
  have hsq : α ^ (2 : O) = α * α := by
    rw [← one_add_one_eq_two, Ordinal.opow_add, Ordinal.opow_one]
  have htarget : α ^ (2 : O) < μ := hsq ▸ mu_isPrincipal_mul hαμ hαμ
  rw [additive_Rn_agreement_le_mu hR hn htarget.le α]
  exact wilken2006_cor_3_10_corrected hQ1 hα1

/-- Helper: any `IsLh (Q1 1) α c` with `c < μ` transfers to `IsLh (R 1) α c` in every `R_n⁺`. -/
private theorem transfer_isLh_of_lt_mu {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {α c : O} (hcμ : c < μ) (hlh : IsLh (Q1 1) α c) :
    IsLh (R 1) α c := by
  refine ⟨(additive_Rn_agreement_le_mu hR hn hcμ.le α).mpr hlh.1, fun y hy => ?_⟩
  by_contra hgt
  have hlt : c < y := lt_of_not_ge hgt
  have hαc : α ≤ c := presented_row_le hQ1 le_rfl hlh.1
  have hsucc_le : Order.succ c ≤ y := Order.succ_le_of_lt hlt
  have hsucc_lt_μ : Order.succ c ≤ μ := Order.succ_le_of_lt hcμ
  have hRsucc : R 1 α (Order.succ c) :=
    rowOne_between hR hn (hαc.trans (Order.le_succ c)) hsucc_le hy
  have hQsucc : Q1 1 α (Order.succ c) :=
    (additive_Rn_agreement_le_mu hR hn hsucc_lt_μ α).mp hRsucc
  exact (Order.lt_succ c).not_ge (hlh.2 hQsucc)

/-- Exact `lh₁` transfer to every `R_n⁺` (`n ≥ 1`) for all non-epsilon `α < μ`. -/
theorem additive_Rn_isLh_add_d_of_lt_mu {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {α : O} (hαμ : α < μ) (hne : (ω : O) ^ α ≠ α) :
    IsLh (R 1) α (α + d α) := by
  have hε : (ω : O) ^ μ = μ := (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have hcμ : α + d α < μ :=
    (hε ▸ isPrincipal_add_omega0_opow μ : IsPrincipal (· + ·) μ) hαμ ((d_le_self α).trans_lt hαμ)
  exact transfer_isLh_of_lt_mu hR hn hcμ (addR1_isLh_add_d_of_nonEpsilon hQ1 hne)

/-- Exact `lh₁` transfer to every `R_n⁺` (`n ≥ 1`) for all non-fixed-point Veblen ordinals `< μ`. -/
theorem additive_Rn_isLh_veblen_of_lt_mu {R : Rows} {n : ℕ} (hR : presents (· ≤ n) true R)
    (hn : 1 ≤ n) {ξ η : O} (hξ : 0 < ξ) (hαμ : Ordinal.veblen ξ η < μ)
    (hξα : ξ < Ordinal.veblen ξ η) (hηα : η < Ordinal.veblen ξ η) :
    IsLh (R 1) (Ordinal.veblen ξ η)
      (Ordinal.veblen ξ η * (1 + ξ) + d ξ + logend η) := by
  have hε : (ω : O) ^ μ = μ := (iv6_intersection_min hQ1 le_rfl).choose_spec.1 0
  have hadd : IsPrincipal (· + ·) μ := hε ▸ isPrincipal_add_omega0_opow μ
  have h1μ : (1 : O) < μ := one_lt_omega0.trans (omega_lt_of_epsilon hε)
  have hcμ : Ordinal.veblen ξ η * (1 + ξ) + d ξ + logend η < μ :=
    hadd (hadd (mu_isPrincipal_mul hαμ (hadd h1μ (hξα.trans hαμ)))
      ((d_le_self ξ).trans_lt (hξα.trans hαμ)))
      ((logend_le_self η).trans_lt (hηα.trans hαμ))
  exact transfer_isLh_of_lt_mu hR hn hcμ (addR1_isLh_veblen_of_index_lt hQ1 hξ hξα hηα)

/-! ### 6. Concrete `< ε₀` Verification via `R1Calculator` (`by decide`) -/

section SubEps0Checks

private def nZero : NONote := ⟨.zero, by decide⟩
private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nTwo : NONote := ⟨.oadd .zero 2 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd nOne.1 1 .zero, by decide⟩
private def nOmegaPlusOne : NONote := ⟨.oadd nOne.1 1 nOne.1, by decide⟩
private def nOmega2 : NONote := ⟨.oadd nTwo.1 1 .zero, by decide⟩
private def nOmega2PlusTwo : NONote := ⟨.oadd nTwo.1 1 nTwo.1, by decide⟩
private def nOmegaPowOmega : NONote := ⟨.oadd nOmega.1 1 .zero, by decide⟩
private def nOmegaPowOmegaPlusOne : NONote := ⟨.oadd nOmega.1 1 nOne.1, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨.oadd nOmega.1 1 nOmegaPlusOne.1, by decide⟩
private def nOmegaPowOmega2 : NONote := ⟨.oadd nOmega2.1 1 .zero, by decide⟩
private def nOmegaPowOmega2PlusTwo : NONote := ⟨.oadd nOmega2.1 1 nTwo.1, by decide⟩
private def nOmegaPowOmega2End : NONote := ⟨.oadd nOmega2.1 1 nOmega2PlusTwo.1, by decide⟩
private def nOmegaPowOmegaPowOmega : NONote := ⟨.oadd nOmegaPowOmega.1 1 .zero, by decide⟩
private def nOmegaPowOmegaPowOmegaPlusOmega : NONote :=
  ⟨.oadd nOmegaPowOmega.1 1 nOmega.1, by decide⟩
private def nOmegaPowOmegaPowOmegaEnd : NONote :=
  ⟨.oadd nOmegaPowOmega.1 1 nOmegaPowOmegaEnd.1, by decide⟩

/-- Pure `R₁` vs. additive `R₁⁺` comparison at `ω`:
pure `R₁` has `endpoint ω = ω + 1`, while additive `R₁⁺` has `d(ω) = logend(1) = 0`, so `lh₁⁺(ω) = ω`. -/
theorem r1calc_omega :
    R1Calculator.endpoint nOmega.1 = nOmegaPlusOne.1 ∧
    R1Calculator.intervalCheck nOmega nOmegaPlusOne = true := by
  decide

/-- Pure `R₁` vs. additive `R₁⁺` comparison at `ω²`:
pure `R₁` has `endpoint (ω²) = ω² + 2`, while additive `R₁⁺` has `d(ω²) = logend(2) = 0`, so `lh₁⁺(ω²) = ω²`. -/
theorem r1calc_omega2 :
    R1Calculator.endpoint nOmega2.1 = nOmega2PlusTwo.1 ∧
    R1Calculator.intervalCheck nOmega2 nOmega2PlusTwo = true := by
  decide

/-- Pure `R₁` vs. additive `R₁⁺` comparison at `ω^ω`:
pure `R₁` has `endpoint (ω^ω) = ω^ω + ω + 1`, while additive `R₁⁺` has `d(ω^ω) = logend(ω) = 1`,
so `lh₁⁺(ω^ω) = ω^ω + 1 < ω^ω + ω + 1`. -/
theorem r1calc_omegaPowOmega :
    R1Calculator.endpoint nOmegaPowOmega.1 = nOmegaPowOmegaEnd.1 ∧
    R1Calculator.intervalCheck nOmegaPowOmega nOmegaPowOmegaPlusOne = true := by
  decide

/-- Pure `R₁` vs. additive `R₁⁺` comparison at `ω^(ω²)` (`d(ω^(ω²)) = logend(ω²) = 2`):
pure `R₁` has `endpoint (ω^(ω²)) = ω^(ω²) + ω² + 2`, while additive `R₁⁺` stops at `ω^(ω²) + 2`. -/
theorem r1calc_omegaPowOmega2 :
    R1Calculator.endpoint nOmegaPowOmega2.1 = nOmegaPowOmega2End.1 ∧
    R1Calculator.intervalCheck nOmegaPowOmega2 nOmegaPowOmega2PlusTwo = true := by
  decide

/-- Pure `R₁` vs. additive `R₁⁺` comparison at `ω^(ω^ω)` (`d(ω^(ω^ω)) = logend(ω^ω) = ω`):
pure `R₁` has `endpoint (ω^(ω^ω)) = ω^(ω^ω) + ω^ω + ω + 1`, while additive `R₁⁺` stops at `ω^(ω^ω) + ω`. -/
theorem r1calc_omegaPowOmegaPowOmega :
    R1Calculator.endpoint nOmegaPowOmegaPowOmega.1 = nOmegaPowOmegaPowOmegaEnd.1 ∧
    R1Calculator.intervalCheck nOmegaPowOmegaPowOmega nOmegaPowOmegaPowOmegaPlusOmega = true := by
  decide

end SubEps0Checks

/-! ### Axiom Verification -/

#print axioms logend_eq_powerTail
#print axioms d_eq_scaleTail
#print axioms le_logend_iff
#print axioms nonEpsilonCap_eq_add_d
#print axioms wilken2006_cor_3_6
#print axioms wilken2006_cor_3_6_zero_counterexample
#print axioms wilken2006_thm_3_5_d
#print axioms wilken2006_thm_3_5_logend
#print axioms wilken2006_thm_3_5_mul
#print axioms addR1_isLh_add_d_of_nonEpsilon
#print axioms wilken2006_thm_3_9_range
#print axioms wilken2006_thm_3_9_full
#print axioms addR1_isLh_veblen_of_index_lt
#print axioms wilken2006_cor_3_10_corrected
#print axioms wilken2006_cor_3_10_veblen
#print axioms wilken2006_cor_3_10_counterexample_zero
#print axioms wilken2006_cor_3_10_counterexample_one
#print axioms wilken2006_cor_4_17_counterexamples
#print axioms mu_mem_range_gamma
#print axioms mu_isPrincipal_mul
#print axioms additive_Rn_agreement_le_mu
#print axioms additive_Rn_wilken2006_thm_3_5
#print axioms additive_Rn_wilken2006_cor_3_6
#print axioms additive_Rn_wilken2006_thm_3_9_full
#print axioms additive_Rn_wilken2006_cor_3_10
#print axioms additive_Rn_isLh_add_d_of_lt_mu
#print axioms additive_Rn_isLh_veblen_of_lt_mu
#print axioms r1calc_omega
#print axioms r1calc_omega2
#print axioms r1calc_omegaPowOmega
#print axioms r1calc_omegaPowOmega2
#print axioms r1calc_omegaPowOmegaPowOmega

end LogicUnity.CrossRepo.RnWilken2006Veblen
