import LogicUnity.CrossRepo.Wilken2021Limit

/-!
# Wilken 2021, Lemma 2.26 (limit level), principal decomposition of `Tₘ`, Lemma 2.29

Clean-room, ordinal-only continuation of `Wilken2021Limit`.  The stepwise comparison machinery of
§2.1 (`Wilken2021Compare`) is transported to the limit functions `ϑₘ = thetaLim Ω m`.

* `starLim Ω m` — the limit `α*ₘ`: `star Ω n m` for `n` large.  `starLim_eq`: it equals
  `star Ω n m ξ` for **every** `n > m` with `ξ ∈ Tⁿₘ₊₁` (`n`-invariance, from `K_agree` and
  `easy_incl`).  Its domain is all of `Tₘ₊₁` (`TLim_eventually`).
* The domain of `ϑₘ` is `θₘ₊₁ = Tₘ₊₁ ∩ Ωₘ₊₂` (`lt_thetaLimSup_iff_TLim`).
* **Lemma 2.26** for `ϑₘ` on `θₘ₊₁`: values in `P ∩ [Ωₘ, Ωₘ₊₁)` (`thetaLim_principal`,
  `Omega_le_thetaLim`, `thetaLim_lt`), injectivity across levels (`thetaLim_inj`), `α*ₘ < ϑₘ(α)`
  (`starLim_lt_thetaLim`) and the comparison (`thetaLim_lt_thetaLim_iff`).
* Principal decomposition: `TLim_principal` (a principal element of `Tᵢ` is a parameter or some
  `ϑₖ(ζ)`, `k ≥ i`, `ζ ∈ Tᵢ ∩ Ωₖ₊₂`), `TLim_theta_inv` (the argument of a `ϑₖ`-value in `Tᵢ` is in
  `Tᵢ`), `TLim_principal_unique` (every principal `x ∈ Tₘ ∩ [Ωₘ, Ωₘ₊₁)` is `ϑₘ(α)` for exactly one
  `α ∈ θₘ₊₁`, and that `α` lies in `Tₘ`).
* Bounds (the content of Lemma 2.4 used later): `ω^ξ ≤ ϑₘ(ξ) ≤ ω^(Ωₘ+ξ+1)` for `ξ < Ωₘ₊₁`.
* **Lemma 2.29**: `ϑₘ(Δ + η) ∈ E_{>Ωₘ} ↔ Δ > 0` (`Ωₘ₊₁ ∣ Δ`, `η < Ωₘ₊₁`), and the form
  `ϑₘ(ξ) ∈ E_{>Ωₘ} ↔ Ωₘ₊₁ ≤ ξ`.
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

/-! ### `n`-invariance of `ξ*ₘ` -/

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

theorem starLim_lt {m : ℕ} {ξ : Ordinal.{0}} (h : TLim Ω (m + 1) ξ) :
    starLim Ω m ξ < Ω (m + 1) := by
  obtain ⟨n₀, hn⟩ := TLim_eventually L h
  rw [starLim_eq L (hn n₀ le_rfl).1 (hn n₀ le_rfl).2]
  exact star_lt L (hn n₀ le_rfl).2

/-! ### Lemma 2.26 for the limit functions `ϑₘ` -/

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

/-- **Lemma 2.26**: `α*ₘ < ϑₘ(α)` for `α ∈ θₘ₊₁`. -/
theorem starLim_lt_thetaLim {m : ℕ} {α : Ordinal.{0}} (hα : α < thetaLimSup Ω (m + 1)) :
    starLim Ω m α < thetaLim Ω m α := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L hα
  obtain ⟨hm, hT, he⟩ := h n₀ le_rfl
  rw [starLim_eq L hm hT, he]
  exact star_lt_theta hm L hT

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

/-- The case of Lemma 2.26 used most often: a larger argument with a smaller value forces the
value below the star of the smaller argument. -/
theorem thetaLim_le_starLim {m : ℕ} {α γ : Ordinal.{0}} (hα : α < thetaLimSup Ω (m + 1))
    (hγ : γ < thetaLimSup Ω (m + 1)) (hγα : γ < α) (h : thetaLim Ω m α < thetaLim Ω m γ) :
    thetaLim Ω m α ≤ starLim Ω m γ :=
  ((thetaLim_lt_thetaLim_iff L hα hγ).1 h).resolve_left fun h' => absurd h'.1 (lt_asymm hγα)

/-- Monotonicity in the opposite case: `α < γ` and `α*ₘ < ϑₘ(γ)` give `ϑₘ(α) < ϑₘ(γ)`. -/
theorem thetaLim_lt_of_lt {m : ℕ} {α γ : Ordinal.{0}} (hα : α < thetaLimSup Ω (m + 1))
    (hγ : γ < thetaLimSup Ω (m + 1)) (hαγ : α < γ) (h : starLim Ω m α < thetaLim Ω m γ) :
    thetaLim Ω m α < thetaLim Ω m γ :=
  (thetaLim_lt_thetaLim_iff L hα hγ).2 (Or.inl ⟨hαγ, h⟩)

/-! ### Principal decomposition of `Tᵢ` -/

omit L in
/-- A principal element of `Tᵢ` is a parameter `< Ωᵢ` or a value `ϑₖ(ζ)` with `k ≥ i`,
`ζ ∈ Tᵢ ∩ Ωₖ₊₂`. -/
theorem TLim_principal {i : ℕ} {x : Ordinal.{0}} (h : TLim Ω i x)
    (hx : IsPrincipal (· + ·) x) :
    x < Ω i ∨ ∃ k ζ, i ≤ k ∧ ζ < Ω (k + 2) ∧ TLim Ω i ζ ∧ x = thetaLim Ω k ζ := by
  induction h with
  | lowΩ h => exact Or.inl h
  | @add a b _ _ iha ihb =>
    rcases principal_add_cases hx with h | h
    · rw [h] at hx ⊢; exact iha hx
    · rw [h] at hx ⊢; exact ihb hx
  | @high k ζ hk hζ hm _ => exact Or.inr ⟨k, ζ, hk, hζ, hm, rfl⟩

/-- Lemma 2.3(c) for `Tᵢ`: normal-form summands of elements of `Tᵢ` are in `Tᵢ`. -/
theorem TLim_summand {i : ℕ} {x : Ordinal.{0}} (h : TLim Ω i x) :
    ∀ e, Summand e x → TLim Ω i (ω ^ e) := by
  induction h with
  | lowΩ hx => exact fun e he => TLim.lowΩ ((summand_le he).trans_lt hx)
  | add _ _ ih₁ ih₂ => exact fun e he => (summand_add he).elim (ih₁ e) (ih₂ e)
  | @high k ζ hk hζ hm _ =>
    intro e he
    rw [summand_principal (thetaLim_principal L k ζ) he]
    exact TLim.high hk hζ hm

/-- The argument of a `ϑₖ`-value in `Tᵢ` (`i ≤ k`) is in `Tᵢ`. -/
theorem TLim_theta_inv {i k : ℕ} {ζ : Ordinal.{0}} (h : TLim Ω i (thetaLim Ω k ζ)) (hik : i ≤ k)
    (hζ : ζ < thetaLimSup Ω (k + 1)) : TLim Ω i ζ := by
  rcases TLim_principal h (thetaLim_principal L k ζ) with h1 | ⟨k', ζ', hk', hζ', hT, he⟩
  · exact absurd h1 (not_lt.2 ((L.strictMono.monotone hik).trans (Omega_le_thetaLim L k ζ)))
  · obtain ⟨-, he'⟩ := thetaLim_inj L (TLim_dom L hT hk' hζ') hζ he.symm
    rw [← he']
    exact hT

/-- **Unique decomposition** (Lemma 2.26 / the remark after Cor. 2.19): every principal
`x ∈ Tₘ ∩ [Ωₘ, Ωₘ₊₁)` is `ϑₘ(α)` for exactly one `α` in the domain `θₘ₊₁`, and that `α ∈ Tₘ`. -/
theorem TLim_principal_unique {m : ℕ} {x : Ordinal.{0}} (h : TLim Ω m x)
    (hx : IsPrincipal (· + ·) x) (h1 : Ω m ≤ x) (h2 : x < Ω (m + 1)) :
    ∃ α, (α < thetaLimSup Ω (m + 1) ∧ TLim Ω m α ∧ x = thetaLim Ω m α) ∧
      ∀ γ, γ < thetaLimSup Ω (m + 1) → x = thetaLim Ω m γ → γ = α := by
  rcases TLim_principal h hx with h3 | ⟨k, ζ, hk, hζ, hT, he⟩
  · exact absurd h3 (not_lt.2 h1)
  · have hkm : k = m := by
      by_contra hne
      have : m + 1 ≤ k := by omega
      exact absurd ((L.strictMono.monotone this).trans (he ▸ Omega_le_thetaLim L k ζ))
        (not_le.2 h2)
    subst hkm
    have hd := TLim_dom L hT le_rfl hζ
    exact ⟨ζ, ⟨hd, hT, he⟩, fun γ hγ he' => (thetaLim_inj L hγ hd (he'.symm.trans he)).2⟩

end LimBasic

/-! ### Bounds `ω^ξ ≤ ϑⁿₘ(ξ) ≤ ω^(Ωₘ+ξ+1)` and Lemma 2.29 -/

section Epsilon

variable {n m : ℕ} (hm : m < n) (L : Ladder Ω)
include hm L

theorem theta_strictMono_low {x y : Ordinal.{0}} (hxy : x < y) (hy : y < Ω (m + 1)) :
    theta Ω n m x < theta Ω n m y :=
  theta_lt_theta hm hxy (theta_lt_of_lt hm L hy) (Hull.lowβ (hxy.trans (lt_theta hm L hy)))
    (theta_lt_of_lt hm L (hxy.trans hy))

theorem theta_eq_opow {x : Ordinal.{0}} : ∃ g : Ordinal.{0}, ω ^ g = theta Ω n m x := by
  have hne : theta Ω n m x ≠ 0 := ((L.pos m).trans_le (Omega_le_theta hm L)).ne'
  obtain ⟨g, hg⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 (theta_principal hm L)).resolve_left
    hne
  exact ⟨g, hg⟩

/-- Lower bound: `ω^ξ ≤ ϑⁿₘ(ξ)` for `ξ < Ωₘ₊₁` (`ϑⁿₘ` is strictly increasing there with
principal values). -/
theorem opow_le_theta {ξ : Ordinal.{0}} (hξ : ξ < Ω (m + 1)) : ω ^ ξ ≤ theta Ω n m ξ := by
  refine WellFoundedLT.induction
    (motive := fun ξ => ξ < Ω (m + 1) → ω ^ ξ ≤ theta Ω n m ξ) ξ ?_ hξ
  intro ξ IH hξ
  obtain ⟨g, hg⟩ := theta_eq_opow hm L (x := ξ)
  rw [← hg]
  refine opow_le_opow_right omega0_pos (le_of_forall_lt fun y hy => ?_)
  have h1 : ω ^ y < ω ^ g :=
    (IH y hy (hy.trans hξ)).trans_lt (by rw [hg]; exact theta_strictMono_low hm L hy hξ)
  exact (opow_lt_opow_iff_right one_lt_omega0).1 h1

omit hm in
theorem omega0_lt_Omega_succ : ω < Ω (m + 1) := by
  rw [← L.card_ord m, ← Cardinal.ord_aleph0, Cardinal.ord_lt_ord]; exact L.aleph0_lt m

/-- Upper bound: `ϑⁿₘ(ξ) ≤ ω^(Ωₘ+ξ+1)` for `ξ < Ωₘ₊₁`. -/
theorem theta_le_opow {ξ : Ordinal.{0}} (hξ : ξ < Ω (m + 1)) :
    theta Ω n m ξ ≤ ω ^ (Ω m + ξ + 1) := by
  refine WellFoundedLT.induction
    (motive := fun ξ => ξ < Ω (m + 1) → theta Ω n m ξ ≤ ω ^ (Ω m + ξ + 1)) ξ ?_ hξ
  intro ξ IH hξ
  have hΩ : IsPrincipal (· ^ ·) (Ω (m + 1)) := by
    rw [← L.card_ord m]; exact isPrincipal_opow_ord (L.aleph0_lt m).le
  have harg : Ω m + ξ + 1 < Ω (m + 1) := L.add_one_lt (L.principal (m + 1) (L.lt_succ m) hξ)
  have hlt : ω ^ (Ω m + ξ + 1) < Ω (m + 1) := hΩ (omega0_lt_Omega_succ L) harg
  have hP : IsPrincipal (· + ·) (ω ^ (Ω m + ξ + 1)) := isPrincipal_add_omega0_opow _
  have hle : Ω m + ξ + 1 ≤ ω ^ (Ω m + ξ + 1) := right_le_opow _ one_lt_omega0
  have hΩθ : Ω m < ω ^ (Ω m + ξ + 1) :=
    (le_self_add.trans_lt (Order.lt_add_one_iff.2 le_rfl)).trans_le hle
  have hξθ : ξ < ω ^ (Ω m + ξ + 1) :=
    (le_add_self.trans_lt (Order.lt_add_one_iff.2 le_rfl)).trans_le hle
  refine theta_le_of_candidate hm ⟨hlt, fun x hx hxΩ => ?_, Hull.lowβ hξθ⟩
  revert hxΩ
  induction hx with
  | lowΩ h => exact fun _ => h.trans hΩθ
  | lowβ h => exact fun _ => h
  | add _ _ ih₁ ih₂ =>
    exact fun hy => hP (ih₁ (lt_of_le_of_lt le_self_add hy)) (ih₂ (lt_of_le_of_lt le_add_self hy))
  | high hk hkn _ _ _ =>
    exact fun hy => absurd hy (not_lt.2 (Omega_succ_le_theta_high L hk hkn _))
  | @self z hz _ _ =>
    intro _
    refine (IH z hz (hz.trans hξ)).trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 ?_)
    calc Ω m + z + 1 = Ω m + (z + 1) := add_assoc _ _ _
      _ ≤ Ω m + ξ := (add_le_add_iff_left (Ω m)).2 (Order.add_one_le_of_lt hz)
      _ < Ω m + ξ + 1 := Order.lt_add_one_iff.2 le_rfl

/-- **Lemma 2.29**, stepwise form: for `ξ ∈ Tⁿₘ₊₁`, `ϑⁿₘ(ξ)` is an epsilon number above `Ωₘ`
iff `Ωₘ₊₁ ≤ ξ`. -/
theorem theta_epsilon_iff {ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) :
    (ω ^ theta Ω n m ξ = theta Ω n m ξ ∧ Ω m < theta Ω n m ξ) ↔ Ω (m + 1) ≤ ξ := by
  have hθ := theta_lt_of_Tp L hm hξ
  have hP := theta_principal hm L (α := ξ)
  constructor
  · rintro ⟨he, hlt⟩
    by_contra hcon
    have hξ' : ξ < Ω (m + 1) := not_le.1 hcon
    have h2 : ω ^ theta Ω n m ξ ≤ ω ^ (Ω m + ξ + 1) := by
      rw [he]; exact theta_le_opow hm L hξ'
    have h3 := (opow_le_opow_iff_right one_lt_omega0).1 h2
    have h1 : (1 : Ordinal.{0}) < theta Ω n m ξ :=
      (Order.one_le_iff_pos.2 (L.pos m)).trans_lt hlt
    exact absurd h3 (not_le.2 (hP (hP hlt (lt_theta hm L hξ')) h1))
  · intro hle
    have hlow : ∀ x < theta Ω n m ξ, theta Ω n m x < theta Ω n m ξ := by
      intro x hx
      have hx1 : x < Ω (m + 1) := hx.trans hθ
      have hmem : C Ω n m ξ (theta Ω n m ξ) x := ((lt_theta_iff hm hθ).1 hx).1
      exact (lt_theta_iff hm hθ).2 ⟨Hull.self (hx1.trans_le hle) hmem, theta_lt_of_lt hm L hx1⟩
    have key : ∀ x < theta Ω n m ξ, ω ^ x < theta Ω n m ξ := fun x hx =>
      (opow_le_theta hm L (hx.trans hθ)).trans_lt (hlow x hx)
    obtain ⟨g, hg⟩ := theta_eq_opow hm L (x := ξ)
    have hge : theta Ω n m ξ ≤ g := le_of_forall_lt fun x hx =>
      (opow_lt_opow_iff_right one_lt_omega0).1 (by rw [hg]; exact key x hx)
    have hgle : g ≤ theta Ω n m ξ := (right_le_opow g one_lt_omega0).trans_eq hg
    have hgeq : g = theta Ω n m ξ := le_antisymm hgle hge
    refine ⟨by rw [← hgeq]; exact hg.trans hgeq.symm, ?_⟩
    have h0 := hlow 0 ((L.pos m).trans_le (Omega_le_theta hm L))
    rwa [theta_zero hm L] at h0

end Epsilon

section LimEpsilon

variable (L : Ladder Ω)
include L

/-- Lower bound at the limit: `ω^ξ ≤ ϑₘ(ξ)` for `ξ < Ωₘ₊₁`. -/
theorem opow_le_thetaLim {m : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < Ω (m + 1)) :
    ω ^ ξ ≤ thetaLim Ω m ξ := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L (hξ.trans (Omega_lt_thetaLimSup L m))
  obtain ⟨hm, -, he⟩ := h n₀ le_rfl
  rw [he]; exact opow_le_theta hm L hξ

/-- Upper bound at the limit: `ϑₘ(ξ) ≤ ω^(Ωₘ+ξ+1)` for `ξ < Ωₘ₊₁`. -/
theorem thetaLim_le_opow {m : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < Ω (m + 1)) :
    thetaLim Ω m ξ ≤ ω ^ (Ω m + ξ + 1) := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L (hξ.trans (Omega_lt_thetaLimSup L m))
  obtain ⟨hm, -, he⟩ := h n₀ le_rfl
  rw [he]; exact theta_le_opow hm L hξ

/-- **Lemma 2.29** at the limit, argument form: for `ξ ∈ θₘ₊₁`,
`ϑₘ(ξ) ∈ E_{>Ωₘ} ↔ Ωₘ₊₁ ≤ ξ`. -/
theorem thetaLim_epsilon_iff {m : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (m + 1)) :
    (ω ^ thetaLim Ω m ξ = thetaLim Ω m ξ ∧ Ω m < thetaLim Ω m ξ) ↔ Ω (m + 1) ≤ ξ := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L hξ
  obtain ⟨hm, hT, he⟩ := h n₀ le_rfl
  rw [he]; exact theta_epsilon_iff hm L hT

/-- **Lemma 2.29** (= 4.3 of [55]) in Wilken's form: for `α = ϑₘ(Δ + η)` with `Ωₘ₊₁ ∣ Δ`,
`η < Ωₘ₊₁` (Convention 2.28), `α ∈ E_{>Ωₘ}` iff `Δ > 0`.  (`m = 0`: `E_{>τ}`.) -/
theorem thetaLim_epsilon_iff_Delta {m : ℕ} {Δ η : Ordinal.{0}} (hΔ : Ω (m + 1) ∣ Δ)
    (hη : η < Ω (m + 1)) (hξ : Δ + η < thetaLimSup Ω (m + 1)) :
    (ω ^ thetaLim Ω m (Δ + η) = thetaLim Ω m (Δ + η) ∧ Ω m < thetaLim Ω m (Δ + η)) ↔ 0 < Δ := by
  rw [thetaLim_epsilon_iff L hξ]
  constructor
  · intro h
    rcases eq_or_ne Δ 0 with rfl | hne
    · rw [zero_add] at h; exact absurd h (not_le.2 hη)
    · exact pos_iff_ne_zero.2 hne
  · intro h
    exact (Ordinal.le_of_dvd h.ne' hΔ).trans le_self_add

end LimEpsilon

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.principal_add_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_thetaLimSup_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLimSup_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_lt_thetaLimSup
#print axioms LogicUnity.CrossRepo.Wilken2021.dom_le_thetaLimSup
#print axioms LogicUnity.CrossRepo.Wilken2021.eventually_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_eventually
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_eventually
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_thetaLimSup_iff_TLim
#print axioms LogicUnity.CrossRepo.Wilken2021.Tp_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.star_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.star_eq_of_le
#print axioms LogicUnity.CrossRepo.Wilken2021.starIndex_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_le_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_pos
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_inj
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_lt_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_lt_thetaLim_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_le_starLim
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_lt_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_theta_inv
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_principal_unique
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_strictMono_low
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_eq_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_le_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.omega0_lt_Omega_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_le_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.theta_epsilon_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_le_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_le_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_epsilon_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_epsilon_iff_Delta
