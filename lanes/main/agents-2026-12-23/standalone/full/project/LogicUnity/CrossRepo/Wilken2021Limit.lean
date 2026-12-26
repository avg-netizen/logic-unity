-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Limit; 126 of 237 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1107, which presents the file).
import Mathlib.Order.Lattice.Nat
import LogicUnity.CrossRepo.Wilken2021EndExt

/-! # Wilken2021Limit

12 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`thetaLimSup`, `limIndex`, `thetaLim`, `TLim`, `thetaLim_eq`, `Omega_lt_thetaSup_top`,
`thetaLim_eq_of_lt_dom`, `T_mono`, `TLim_iff`, `TLim_iff_lt`, `TLim_zero_iff_lt_oneInf`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-- `θₘ := sup_{n>m} θⁿₘ` (Definition 2.17). -/
noncomputable def thetaLimSup (Ω : ℕ → Ordinal.{0}) (m : ℕ) : Ordinal.{0} :=
  ⨆ d : ℕ, thetaSup Ω (d + m + 1) m

/-- The least system index `n > m + 1` with `α < θⁿₘ₊₁` (junk `m + 2` if there is none). -/
noncomputable def limIndex (Ω : ℕ → Ordinal.{0}) (m : ℕ) (α : Ordinal.{0}) : ℕ :=
  sInf {d : ℕ | α < thetaSup Ω (d + m + 2) (m + 1)} + m + 2

/-- Definition 2.17: `ϑₘ(α) := ϑⁿₘ(α)` for `n` large enough that `α < θⁿₘ₊₁`. -/
noncomputable def thetaLim (Ω : ℕ → Ordinal.{0}) (m : ℕ) (α : Ordinal.{0}) : Ordinal.{0} :=
  theta Ω (limIndex Ω m α) m α

/-- Definition 2.17: the system `Tₘ`, built from `Ωₘ` by `+` and the limit functions `ϑₖ`,
`k ≥ m`, applied to arguments below `Ωₖ₊₂`. -/
inductive TLim (Ω : ℕ → Ordinal.{0}) (m : ℕ) : Ordinal.{0} → Prop
  | lowΩ {ξ : Ordinal.{0}} : ξ < Ω m → TLim Ω m ξ
  | add {ξ η : Ordinal.{0}} : TLim Ω m ξ → TLim Ω m η → TLim Ω m (ξ + η)
  | high {k : ℕ} {ξ : Ordinal.{0}} : m ≤ k → ξ < Ω (k + 2) → TLim Ω m ξ →
      TLim Ω m (thetaLim Ω k ξ)

variable {Ω : ℕ → Ordinal.{0}}

section Limit

variable (L : Ladder Ω)

include L

/-- Well-definedness of `ϑₘ` (Def. 2.17): `ϑₘ(α) = ϑⁿₘ(α)` for every `n > m + 1` with
`α < θⁿₘ₊₁`. -/
theorem thetaLim_eq {m n : ℕ} (hmn : m + 1 < n) {α : Ordinal.{0}}
    (hα : α < thetaSup Ω n (m + 1)) : thetaLim Ω m α = theta Ω n m α := by
  have hS : n - m - 2 ∈ {d : ℕ | α < thetaSup Ω (d + m + 2) (m + 1)} := by
    show α < thetaSup Ω (n - m - 2 + m + 2) (m + 1)
    rwa [show n - m - 2 + m + 2 = n by omega]
  have hmem := Nat.sInf_mem ⟨_, hS⟩
  have hle := Nat.sInf_le hS
  set d₀ := sInf {d : ℕ | α < thetaSup Ω (d + m + 2) (m + 1)} with hd₀
  have step : ∀ j, theta Ω (d₀ + m + 2 + j) m α = theta Ω (d₀ + m + 2) m α := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, show d₀ + m + 2 + (j + 1) = d₀ + m + 2 + j + 1 by omega]
      refine (agree L (n := d₀ + m + 2 + j) m (by omega) α ?_).symm
      unfold dom
      rw [if_pos (show m + 1 < d₀ + m + 2 + j by omega)]
      exact lt_of_lt_of_le hmem (thetaSup_mono L (m := m + 1) (n := d₀ + m + 2)
        (n' := d₀ + m + 2 + j) (by omega) (by omega))
  unfold thetaLim limIndex
  have := step (n - (d₀ + m + 2))
  rw [show d₀ + m + 2 + (n - (d₀ + m + 2)) = n by omega] at this
  rw [← hd₀]
  exact this.symm

theorem Omega_lt_thetaSup_top (n : ℕ) : Ω n < thetaSup Ω (n + 1) n := by
  have h1 : bigTheta Ω (n + 1) 1 n = Ω n := by
    rw [bigTheta_top (by omega)]
    exact theta_zero (Nat.lt_succ_self n) L
  rw [← h1]
  exact lt_thetaSup L (Nat.lt_succ_self n) 1

/-- `ϑₘ(α) = ϑⁿₘ(α)` on the whole end-extension domain of `ϑⁿₘ`. -/
theorem thetaLim_eq_of_lt_dom {m n : ℕ} (hm : m < n) {α : Ordinal.{0}}
    (hα : α < dom Ω n m) : thetaLim Ω m α = theta Ω n m α := by
  by_cases h : m + 1 < n
  · unfold dom at hα
    rw [if_pos h] at hα
    exact thetaLim_eq L h hα
  · have hn : n = m + 1 := by omega
    subst hn
    have hα' : α < Ω (m + 1) := by unfold dom at hα; rwa [if_neg h] at hα
    rw [thetaLim_eq L (by omega : m + 1 < m + 1 + 1)
      (hα'.trans (Omega_lt_thetaSup_top L (m + 1)))]
    exact (agree L m hm α hα).symm

theorem T_mono {m n n' : ℕ} (hm : m < n) (hnn' : n ≤ n') {x : Ordinal.{0}}
    (h : T Ω n m x) : T Ω n' m x := by
  induction n', hnn' using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact T_subset L (hm.trans_le hk) ih

/-- **Theorem 2.18**, first part: `Tₘ = ⋃_{n>m} Tⁿₘ`.  The proof shows that `Tₘ` is
well defined: every argument `ξ ∈ Tₘ ∩ Ωₖ₊₂` of `ϑₖ` lies in its domain. -/
theorem TLim_iff {m : ℕ} {x : Ordinal.{0}} : TLim Ω m x ↔ ∃ n, m < n ∧ T Ω n m x := by
  constructor
  · intro h
    induction h with
    | lowΩ hx => exact ⟨m + 1, Nat.lt_succ_self m, Hull.lowΩ hx⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨n₁, h₁, t₁⟩ := ih₁
      obtain ⟨n₂, h₂, t₂⟩ := ih₂
      have t₁' := T_mono L h₁ (le_max_left n₁ n₂) t₁
      have t₂' := T_mono L h₂ (le_max_right n₁ n₂) t₂
      unfold T at t₁' t₂'
      exact ⟨max n₁ n₂, lt_of_lt_of_le h₁ (le_max_left _ _), Hull.add t₁' t₂'⟩
    | @high k ξ hmk hξ _ ih =>
      obtain ⟨n, hn, hT⟩ := ih
      have hkn' : k + 1 < max n (k + 2) :=
        lt_of_lt_of_le (Nat.lt_succ_self (k + 1)) (le_max_right n (k + 2))
      have hT' : T Ω (max n (k + 2)) m ξ := T_mono L hn (le_max_left _ _) hT
      have hdom : ξ < dom Ω (max n (k + 2)) k :=
        lt_dom L hmk (by omega) zero_le hT' hξ
      rw [thetaLim_eq_of_lt_dom L (by omega) hdom]
      refine ⟨max n (k + 2), lt_of_lt_of_le hn (le_max_left _ _), ?_⟩
      unfold T at hT' ⊢
      rcases hmk.lt_or_eq with hmk' | rfl
      · exact Hull.high hmk' (by omega) hξ hT'
      · exact Hull.self hξ hT'
  · rintro ⟨n, hn, h⟩
    unfold T at h
    induction h with
    | lowΩ hx => exact TLim.lowΩ hx
    | lowβ hx => exact absurd hx (not_lt_zero0 _)
    | add _ _ ih₁ ih₂ => exact TLim.add ih₁ ih₂
    | @high k ξ hk hkn hξ hmem ih =>
      rw [← thetaLim_eq_of_lt_dom L hkn (lt_dom L hk.le hkn zero_le hmem hξ)]
      exact TLim.high hk.le hξ ih
    | @self ξ hξ hmem ih =>
      rw [← thetaLim_eq_of_lt_dom L hn (lt_dom L le_rfl hn zero_le hmem hξ)]
      exact TLim.high le_rfl hξ ih

/-- **Theorem 2.18**, second part: `Tₘ ∩ Ωₘ₊₁ = θₘ`. -/
theorem TLim_iff_lt {m : ℕ} {x : Ordinal.{0}} (hx : x < Ω (m + 1)) :
    TLim Ω m x ↔ x < thetaLimSup Ω m := by
  rw [TLim_iff L]
  constructor
  · rintro ⟨n, hn, hT⟩
    have h := (T_iff_lt_thetaSup L hn hx).1 hT
    have hidx : n - m - 1 + m + 1 = n := by omega
    refine h.trans_le ?_
    have := Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + m + 1) m) (n - m - 1)
    simp only [hidx] at this
    exact this
  · intro h
    obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 h
    exact ⟨d + m + 1, by omega, (T_iff_lt_thetaSup L (by omega) hx).2 hd⟩

omit L in
theorem oneInf_eq_thetaLimSup : oneInf Ω = thetaLimSup Ω 0 := rfl

/-- **Convention 2.20**: `τ^∞ = Tτ ∩ Ω₁ = θ₀`. -/
theorem TLim_zero_iff_lt_oneInf {x : Ordinal.{0}} (hx : x < Ω 1) :
    TLim Ω 0 x ↔ x < oneInf Ω := by
  rw [oneInf_eq_thetaLimSup]
  exact TLim_iff_lt L hx

end Limit

end LogicUnity.CrossRepo.Wilken2021
