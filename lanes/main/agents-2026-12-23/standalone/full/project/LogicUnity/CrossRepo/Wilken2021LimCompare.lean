-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021LimCompare; 145 of 474 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1109, which presents the file).
import LogicUnity.CrossRepo.Wilken2021Limit

/-! # Wilken2021LimCompare

24 of the 41 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`starLim`, `principal_add_cases`, `Omega_lt_thetaLimSup`, `dom_le_thetaLimSup`, `TLim_eventually`, `TLim_dom`,
`lt_thetaLimSup_iff_TLim`, `starLim_eq`, `thetaLim_principal`, `Omega_le_thetaLim`, `thetaLim_pos`,
`thetaLim_lt`, `thetaLim_inj`, `thetaLim_lt_thetaLim_iff`, `omega0_lt_Omega_succ`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- The least system index `n > m` with `ξ ∈ Tⁿₘ₊₁` (junk `m + 1` if none). -/
noncomputable def starIndex (Ω : ℕ → Ordinal.{0}) (m : ℕ) (ξ : Ordinal.{0}) : ℕ :=
  sInf {d : ℕ | Tp Ω (d + m + 1) m ξ} + m + 1

/-- The limit `ξ*ₘ` (Def. 2.23 / Remark 2.25.3, semantic): `star Ω n m ξ` for `n` large. -/
noncomputable def starLim (Ω : ℕ → Ordinal.{0}) (m : ℕ) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  star Ω (starIndex Ω m ξ) m ξ

/-- `a + b` additively principal forces `a + b = a` or `a + b = b`. -/
theorem principal_add_cases {a b : Ordinal.{0}} (hx : IsPrincipal (· + ·) (a + b)) :
    a + b = a ∨ a + b = b := by
  rcases (le_add_self : b ≤ a + b).lt_or_eq with hb | hb
  · exact Or.inl (le_antisymm le_self_add (not_lt.1 fun h => lt_irrefl _ (hx h hb))).symm
  · exact Or.inr hb.symm

theorem lt_thetaLimSup_iff {k : ℕ} {ξ : Ordinal.{0}} :
    ξ < thetaLimSup Ω (k + 1) ↔ ∃ n, k + 1 < n ∧ ξ < thetaSup Ω n (k + 1) := by
  unfold thetaLimSup
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Ordinal.lt_iSup_iff.1 h
    exact ⟨d + (k + 1) + 1, by omega, hd⟩
  · rintro ⟨n, hn, h⟩
    refine h.trans_le ?_
    have := Ordinal.le_iSup (fun d : ℕ => thetaSup Ω (d + (k + 1) + 1) (k + 1)) (n - (k + 1) - 1)
    simp only [show n - (k + 1) - 1 + (k + 1) + 1 = n by omega] at this
    exact this

section LimBasic

variable (L : Ladder Ω)

include L

theorem thetaLimSup_lt (k : ℕ) : thetaLimSup Ω k < Ω (k + 1) :=
  L.iSup_nat_lt fun _ => thetaSup_lt L (by omega)

theorem Omega_lt_thetaLimSup (k : ℕ) : Ω (k + 1) < thetaLimSup Ω (k + 1) :=
  lt_thetaLimSup_iff.2 ⟨k + 1 + 1, by omega, Omega_lt_thetaSup_top L (k + 1)⟩

theorem dom_le_thetaLimSup (n k : ℕ) : dom Ω n k ≤ thetaLimSup Ω (k + 1) := by
  unfold dom
  split_ifs with h
  · exact le_of_forall_lt fun ξ hξ => lt_thetaLimSup_iff.2 ⟨n, h, hξ⟩
  · exact (Omega_lt_thetaLimSup L k).le

/-- An argument in the domain `θₖ₊₁` of `ϑₖ` is in the domain of `ϑⁿₖ` for all large `n`. -/
theorem eventually_dom {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (k + 1)) :
    ∃ n₀, ∀ n, n₀ ≤ n → k < n ∧ ξ < dom Ω n k := by
  obtain ⟨n₀, hn₀, h⟩ := lt_thetaLimSup_iff.1 hξ
  refine ⟨n₀, fun n hn => ⟨by omega, ?_⟩⟩
  unfold dom
  rw [if_pos (by omega)]
  exact h.trans_le (thetaSup_mono L hn₀ hn)

theorem thetaLim_eventually {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (k + 1)) :
    ∃ n₀, ∀ n, n₀ ≤ n → k < n ∧ Tp Ω n k ξ ∧ thetaLim Ω k ξ = theta Ω n k ξ := by
  obtain ⟨n₀, h⟩ := eventually_dom L hξ
  exact ⟨n₀, fun n hn => ⟨(h n hn).1, Tp_of_lt_dom L (h n hn).2,
    thetaLim_eq_of_lt_dom L (h n hn).1 (h n hn).2⟩⟩

/-- Elements of `Tₘ₊₁` lie in `Tⁿₘ₊₁ = Cⁿₘ(0, Ωₘ₊₁)` for all large `n`. -/
theorem TLim_eventually {m : ℕ} {ξ : Ordinal.{0}} (h : TLim Ω (m + 1) ξ) :
    ∃ n₀, ∀ n, n₀ ≤ n → m < n ∧ Tp Ω n m ξ := by
  obtain ⟨n₀, hn₀, hT⟩ := (TLim_iff L).1 h
  exact ⟨n₀, fun n hn => ⟨by omega, (Tp_iff_T L (by omega)).2 (T_mono L hn₀ hn hT)⟩⟩

/-- Every element of `Tᵢ ∩ Ωₖ₊₂` (`i ≤ k`) is in the domain `θₖ₊₁` of `ϑₖ`. -/
theorem TLim_dom {i k : ℕ} {ζ : Ordinal.{0}} (h : TLim Ω i ζ) (hik : i ≤ k)
    (hζ : ζ < Ω (k + 2)) : ζ < thetaLimSup Ω (k + 1) := by
  obtain ⟨n, hn, hT⟩ := (TLim_iff L).1 h
  have hT' := T_mono L hn (le_max_left n (k + 2)) hT
  exact (lt_dom L hik (by omega) zero_le hT' hζ).trans_le (dom_le_thetaLimSup L _ _)

/-- The domain of `ϑₘ` is `θₘ₊₁ = Tₘ₊₁ ∩ Ωₘ₊₂`. -/
theorem lt_thetaLimSup_iff_TLim {k : ℕ} {ξ : Ordinal.{0}} :
    ξ < thetaLimSup Ω (k + 1) ↔ TLim Ω (k + 1) ξ ∧ ξ < Ω (k + 2) := by
  constructor
  · intro h
    have h2 : ξ < Ω (k + 2) := h.trans (thetaLimSup_lt L (k + 1))
    exact ⟨(TLim_iff_lt L h2).2 h, h2⟩
  · rintro ⟨h1, h2⟩
    exact (TLim_iff_lt L h2).1 h1

theorem Tp_succ {n m : ℕ} {ξ : Ordinal.{0}} (h : Tp Ω n m ξ) : Tp Ω (n + 1) m ξ := by
  unfold Tp at h ⊢
  exact easy_incl L (fun k _ hkn => agree L k hkn) le_rfl
    (fun _ hξ _ => absurd hξ (not_lt_zero0 _)) h

theorem star_succ {n m : ℕ} (hm : m < n) {ξ : Ordinal.{0}} (h : Tp Ω n m ξ) :
    star Ω n m ξ = star Ω (n + 1) m ξ := by
  have hAg : ∀ k, m < k → k < n → Agree Ω n k := fun k _ hkn => agree L k hkn
  have h' := Tp_succ L h
  apply le_antisymm
  · have h2 : C Ω n m 0 (star Ω (n + 1) m ξ + 1) ξ :=
      K_agree L hm hAg h (Order.add_one_le_of_lt (star_lt L h')) (star_spec L h')
    exact csInf_le' (s := {δ | C Ω n m 0 (δ + 1) ξ}) h2
  · have h2 : C Ω (n + 1) m 0 (star Ω n m ξ + 1) ξ :=
      easy_incl L hAg (Order.add_one_le_of_lt (star_lt L h))
        (fun _ hξ _ => absurd hξ (not_lt_zero0 _)) (star_spec L h)
    exact csInf_le' (s := {δ | C Ω (n + 1) m 0 (δ + 1) ξ}) h2

theorem star_eq_of_le {n n' m : ℕ} (hm : m < n) (hnn : n ≤ n') {ξ : Ordinal.{0}}
    (h : Tp Ω n m ξ) : star Ω n m ξ = star Ω n' m ξ ∧ Tp Ω n' m ξ := by
  induction n', hnn using Nat.le_induction with
  | base => exact ⟨rfl, h⟩
  | succ k hk ih =>
    exact ⟨ih.1.trans (star_succ L (hm.trans_le hk) ih.2), Tp_succ L ih.2⟩

omit L in
theorem starIndex_spec {n m : ℕ} (hm : m < n) {ξ : Ordinal.{0}} (h : Tp Ω n m ξ) :
    m < starIndex Ω m ξ ∧ Tp Ω (starIndex Ω m ξ) m ξ := by
  have hS : n - m - 1 ∈ {d : ℕ | Tp Ω (d + m + 1) m ξ} := by
    show Tp Ω (n - m - 1 + m + 1) m ξ
    rwa [show n - m - 1 + m + 1 = n by omega]
  refine ⟨by unfold starIndex; omega, ?_⟩
  exact Nat.sInf_mem ⟨_, hS⟩

/-- `n`-invariance: `starLim Ω m ξ = ξ*ⁿₘ` for every `n > m` with `ξ ∈ Tⁿₘ₊₁`. -/
theorem starLim_eq {n m : ℕ} (hm : m < n) {ξ : Ordinal.{0}} (h : Tp Ω n m ξ) :
    starLim Ω m ξ = star Ω n m ξ := by
  obtain ⟨h1, h2⟩ := starIndex_spec hm h
  have e1 := (star_eq_of_le L h1 (le_max_left (starIndex Ω m ξ) n) h2).1
  have e2 := (star_eq_of_le L hm (le_max_right (starIndex Ω m ξ) n) h).1
  unfold starLim
  rw [e1, e2]

theorem thetaLim_principal (k : ℕ) (ξ : Ordinal.{0}) : IsPrincipal (· + ·) (thetaLim Ω k ξ) := by
  unfold thetaLim
  exact theta_principal (by unfold limIndex; omega) L

theorem Omega_le_thetaLim (k : ℕ) (ξ : Ordinal.{0}) : Ω k ≤ thetaLim Ω k ξ := by
  unfold thetaLim
  exact Omega_le_theta (by unfold limIndex; omega) L

theorem thetaLim_pos (k : ℕ) (ξ : Ordinal.{0}) : 0 < thetaLim Ω k ξ :=
  (L.pos k).trans_le (Omega_le_thetaLim L k ξ)

theorem thetaLim_lt {k : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (k + 1)) :
    thetaLim Ω k ξ < Ω (k + 1) := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L hξ
  obtain ⟨hk, hT, he⟩ := h n₀ le_rfl
  rw [he]
  exact theta_lt_of_Tp L hk hT

/-- **Lemma 2.26**, injectivity (across levels): on their domains, `ϑⱼ(ζ) = ϑₖ(ξ)` forces
`j = k` and `ζ = ξ`. -/
theorem thetaLim_inj {j k : ℕ} {ζ ξ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω (j + 1))
    (hξ : ξ < thetaLimSup Ω (k + 1)) (h : thetaLim Ω j ζ = thetaLim Ω k ξ) : j = k ∧ ζ = ξ := by
  have hjk : j = k := level_eq L (Omega_le_thetaLim L j ζ) (thetaLim_lt L hζ)
    (h ▸ Omega_le_thetaLim L k ξ) (h ▸ thetaLim_lt L hξ)
  subst hjk
  refine ⟨rfl, ?_⟩
  obtain ⟨n₁, h₁⟩ := thetaLim_eventually L hζ
  obtain ⟨n₂, h₂⟩ := thetaLim_eventually L hξ
  obtain ⟨hk, hT₁, he₁⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨-, hT₂, he₂⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  rw [he₁, he₂] at h
  exact theta_injective hk (theta_lt_of_Tp L hk hT₁) (theta_lt_of_Tp L hk hT₂) h

/-- **Lemma 2.26**, comparison: for `α, γ ∈ θₘ₊₁` (`⊇ Tτ ∩ Ωₘ₊₂`),
`ϑₘ(α) < ϑₘ(γ) ↔ (α < γ ∧ α*ₘ < ϑₘ(γ)) ∨ ϑₘ(α) ≤ γ*ₘ`. -/
theorem thetaLim_lt_thetaLim_iff {m : ℕ} {α γ : Ordinal.{0}} (hα : α < thetaLimSup Ω (m + 1))
    (hγ : γ < thetaLimSup Ω (m + 1)) :
    thetaLim Ω m α < thetaLim Ω m γ ↔
      (α < γ ∧ starLim Ω m α < thetaLim Ω m γ) ∨ thetaLim Ω m α ≤ starLim Ω m γ := by
  obtain ⟨n₁, h₁⟩ := thetaLim_eventually L hα
  obtain ⟨n₂, h₂⟩ := thetaLim_eventually L hγ
  obtain ⟨hm, hTα, heα⟩ := h₁ (max n₁ n₂) (le_max_left _ _)
  obtain ⟨-, hTγ, heγ⟩ := h₂ (max n₁ n₂) (le_max_right _ _)
  rw [starLim_eq L hm hTα, starLim_eq L hm hTγ, heα, heγ]
  exact theta_lt_theta_iff_star hm L hTα hTγ

end LimBasic

section Epsilon

variable {n m : ℕ} (hm : m < n) (L : Ladder Ω)

include hm L

omit hm in
theorem omega0_lt_Omega_succ : ω < Ω (m + 1) := by
  rw [← L.card_ord m, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact L.aleph0_lt m

end Epsilon

end LogicUnity.CrossRepo.Wilken2021
