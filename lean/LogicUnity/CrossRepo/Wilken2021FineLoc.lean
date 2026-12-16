import LogicUnity.CrossRepo.Wilken2021Localization

/-!
# Wilken 2021, §2.2 (second half): Lemma 2.30 and fine localization (Def 2.34 – Lemma 2.39)

Clean-room, ordinal-only continuation of `Wilken2021Localization` (W3).  Throughout, `τ = Ω 0`,
`ϑτ = thetaLim Ω 0`, and an argument of `ϑτ` is split as `Δ + η` with `Ω₁ ∣ Δ`, `η < Ω₁`
(Convention 2.28).

* `IsSupPt Ω Δ η` — `ϑτ(Δ+σ) ≤ η` for all `σ < η`.  `supBelow_eq_iff`: this is exactly
  Wilken's `η = sup_{σ<η} ϑτ(Δ+σ)`; `lt_supBelow_iff`: its negation is `η < sup_{σ<η} ϑτ(Δ+σ)`
  (the sup is always `≥ η`, `le_supBelow`).
* `lemma_2_30` — **Lemma 2.30** for `1 < η`.  `lemma_2_30_exception`: for `τ = 1`, `Δ = 0`,
  `η = 1` the paper's literal statement fails (`η = 0` is excluded trivially).
* `lastSplit` — the split `η =NF η' + η₀` (`η₀ = end(η)`), with existence and uniqueness
  (`lastSplit_spec`, `lastSplit_unique`).
* `bar` — **Definition 2.34** (`ᾱ`), `bar_lt`, `Omega_le_bar`, `bar_isTheta0`.
* `loc_prefix_of_sub`, `loc_prefix_between` — **Lemma 2.36** (`lemma_2_36`).
* `lemma_2_37` — **Lemma 2.37** (localization of `ᾱ`), with the `*`-equation `lemma_2_37_star`
  (needs `τ ≠ 1`; `lemma_2_37_star_exception` is the `τ = 1` counterexample shape).
* `fineIter`, `fineLen`, `fineLoc` — **Definition 2.38**: the τ-fine-localization is
  `(ᾱ^N = τ, …, ᾱ, α)`.  `lemma_2_39`, `lemma_2_39_subseq`: the τ-localization is a subsequence.
* `FineGapAt` — the gap property Lemma 2.40 reduces to; `fineGapAt_of_eq_loc` proves it when
  `β̄ = βₙ₋₁`.  The case `β̄ = ϑτ(Δ + η')` is open (Lemma 2.40 itself is not proved here).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-! ### Level-0 conveniences and `Δ + σ` monotonicity -/

theorem lvl_add_mod0 (ξ : Ordinal.{0}) : lvl Ω 0 ξ + ξ % Ω 1 = ξ := lvl_add_mod 0 ξ

/-- `Δ + a ≤ Γ` for multiples `Δ < Γ` of `a`. -/
theorem dvd_add_le {a Δ Γ : Ordinal.{0}} (hΔ : a ∣ Δ) (hΓ : a ∣ Γ) (h : Δ < Γ) : Δ + a ≤ Γ := by
  obtain ⟨p, rfl⟩ := hΔ
  obtain ⟨q, rfl⟩ := hΓ
  have hpq : p < q := by
    by_contra hqp
    exact absurd h (not_lt.2 (mul_le_mul_right (not_lt.1 hqp) a))
  rw [← mul_add_one]
  exact mul_le_mul_right (Order.add_one_le_of_lt hpq) a

/-- `η` is a *sup point* over the level `Δ`: `ϑτ(Δ+σ) ≤ η` for every `σ < η`.
By `supBelow_eq_iff` this is Wilken's `η = sup_{σ<η} ϑτ(Δ+σ)`. -/
def IsSupPt (Ω : ℕ → Ordinal.{0}) (Δ η : Ordinal.{0}) : Prop :=
  ∀ σ < η, thetaLim Ω 0 (Δ + σ) ≤ η

/-- `sup_{σ<η} ϑτ(Δ+σ)`. -/
noncomputable def supBelow (Ω : ℕ → Ordinal.{0}) (Δ η : Ordinal.{0}) : Ordinal.{0} :=
  sSup ((fun σ => thetaLim Ω 0 (Δ + σ)) '' Iio η)

section Level0

variable (L : Ladder Ω)
include L

theorem lvl_split0 {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) :
    lvl Ω 0 (Δ + η) = Δ ∧ (Δ + η) % Ω 1 = η := lvl_split L hΔ hη

theorem dom0_iff {ξ : Ordinal.{0}} : ξ < thetaLimSup Ω 1 ↔ TLim Ω 1 ξ ∧ ξ < Ω 2 :=
  lt_thetaLimSup_iff_TLim (k := 0) L

theorem mod_lt_thetaLim0 {ξ : Ordinal.{0}} (hd : ξ < thetaLimSup Ω 1) :
    ξ % Ω 1 < thetaLim Ω 0 ξ := mod_lt_thetaLim L hd

theorem thetaLim_zero (m : ℕ) : thetaLim Ω m 0 = Ω m := by
  unfold thetaLim
  exact theta_zero (by unfold limIndex; omega) L

theorem TLim_one_lvl {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (h : TLim Ω 1 (Δ + η)) : TLim Ω 1 Δ := by
  have := TLim_lvl L (m := 0) h
  rwa [(lvl_split0 L hΔ hη).1] at this

theorem TLim_zero_mod {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (h : TLim Ω 0 (Δ + η)) : TLim Ω 0 η := by
  have := TLim_mod L (m := 0) h
  rwa [(lvl_split0 L hΔ hη).2] at this

theorem TLim_zero_lvl {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (h : TLim Ω 0 (Δ + η)) : TLim Ω 0 Δ := by
  have := TLim_lvl L (m := 0) h
  rwa [(lvl_split0 L hΔ hη).1] at this

theorem dom_add {Δ σ : Ordinal.{0}} (hΔT : TLim Ω 1 Δ) (hσ : σ < Ω 1) (h2 : Δ + σ < Ω 2) :
    Δ + σ < thetaLimSup Ω 1 :=
  (dom0_iff L).2 ⟨TLim.add hΔT (TLim.lowΩ hσ), h2⟩

/-- `(Δ + σ)* ≤ max(Δ*, σ)` for `σ < Ω₁`. -/
theorem starLim_add_low {Δ σ : Ordinal.{0}} (hΔT : TLim Ω 1 Δ) (hσ : σ < Ω 1) :
    starLim Ω 0 (Δ + σ) ≤ max (starLim Ω 0 Δ) σ :=
  (starLim_add_le (m := 0) L hΔT (TLim.lowΩ hσ)).trans
    (max_le_max le_rfl (starLim_le_self (m := 0) L (TLim.lowΩ hσ) hσ))

theorem starLim_lvl_le {ξ : Ordinal.{0}} (hξ : TLim Ω 1 ξ) :
    starLim Ω 0 (lvl Ω 0 ξ) ≤ starLim Ω 0 ξ :=
  starLim_le_of_summands (m := 0) L hξ fun _ he => (summand_split L (m := 1)).1 he

theorem starLim_Delta_le {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (h : TLim Ω 1 (Δ + η)) : starLim Ω 0 Δ ≤ starLim Ω 0 (Δ + η) := by
  have := starLim_lvl_le L h
  rwa [(lvl_split0 L hΔ hη).1] at this

/-- `σ < ϑτ(Δ + σ)`. -/
theorem lt_thetaLim_add {Δ σ : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hσ : σ < Ω 1)
    (hd : Δ + σ < thetaLimSup Ω 1) : σ < thetaLim Ω 0 (Δ + σ) := by
  have := mod_lt_thetaLim0 L hd
  rwa [(lvl_split0 L hΔ hσ).2] at this

/-- On a fixed level `Δ`, `σ ↦ ϑτ(Δ + σ)` is strictly increasing on `[0, Ω₁)`. -/
theorem thetaLim_add_lt {Δ σ σ' : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hσσ' : σ < σ')
    (hσ' : σ' < Ω 1) (hd : Δ + σ' < thetaLimSup Ω 1) :
    thetaLim Ω 0 (Δ + σ) < thetaLim Ω 0 (Δ + σ') := by
  have hT := (dom0_iff L).1 hd
  have hΔT : TLim Ω 1 Δ := TLim_one_lvl L hΔ hσ' hT.1
  have hσ : σ < Ω 1 := hσσ'.trans hσ'
  have hlt : Δ + σ < Δ + σ' := (add_lt_add_iff_left Δ).2 hσσ'
  have hd' : Δ + σ < thetaLimSup Ω 1 := dom_add L hΔT hσ (hlt.trans hT.2)
  refine thetaLim_lt_of_lt (m := 0) L hd' hd hlt ?_
  refine (starLim_add_low L hΔT hσ).trans_lt (max_lt ?_ ?_)
  · exact (starLim_Delta_le L hΔ hσ' hT.1).trans_lt (starLim_lt_thetaLim (m := 0) L hd)
  · exact hσσ'.trans (lt_thetaLim_add L hΔ hσ' hd)

theorem thetaLim_add_le {Δ σ σ' : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hσσ' : σ ≤ σ')
    (hσ' : σ' < Ω 1) (hd : Δ + σ' < thetaLimSup Ω 1) :
    thetaLim Ω 0 (Δ + σ) ≤ thetaLim Ω 0 (Δ + σ') := by
  rcases hσσ'.lt_or_eq with h | rfl
  · exact (thetaLim_add_lt L hΔ h hσ' hd).le
  · exact le_rfl

/-! ### `sup_{σ<η} ϑτ(Δ+σ)` -/

section Sup

variable {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) (hd : Δ + η < thetaLimSup Ω 1)
include hΔ hη hd

theorem dom0_le {σ : Ordinal.{0}} (hσ : σ ≤ η) : Δ + σ < thetaLimSup Ω 1 := by
  have hT := (dom0_iff L).1 hd
  exact dom_add L (TLim_one_lvl L hΔ hη hT.1) (hσ.trans_lt hη)
    ((add_le_add_iff_left Δ).2 hσ |>.trans_lt hT.2)

theorem supBelow_bdd : BddAbove ((fun σ => thetaLim Ω 0 (Δ + σ)) '' Iio η) := by
  refine ⟨Ω 1, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact (thetaLim_lt (k := 0) L (dom0_le L hΔ hη hd (le_of_lt hσ))).le

/-- The sup is always at least `η` (because `σ < ϑτ(Δ+σ)`). -/
theorem le_supBelow : η ≤ supBelow Ω Δ η :=
  le_of_forall_lt fun σ hσ =>
    (lt_thetaLim_add L hΔ (hσ.trans hη) (dom0_le L hΔ hη hd hσ.le)).trans_le
      (le_csSup (supBelow_bdd L hΔ hη hd) ⟨σ, hσ, rfl⟩)

theorem supBelow_le_iff : supBelow Ω Δ η ≤ η ↔ IsSupPt Ω Δ η := by
  unfold supBelow
  rw [csSup_le_iff' (supBelow_bdd L hΔ hη hd)]
  constructor
  · intro h σ hσ
    exact h _ ⟨σ, hσ, rfl⟩
  · rintro h _ ⟨σ, hσ, rfl⟩
    exact h σ hσ

/-- `IsSupPt` is Wilken's `η = sup_{σ<η} ϑτ(Δ + σ)`. -/
theorem supBelow_eq_iff : η = supBelow Ω Δ η ↔ IsSupPt Ω Δ η := by
  rw [← supBelow_le_iff L hΔ hη hd]
  exact ⟨fun h => h.symm.le, fun h => le_antisymm (le_supBelow L hΔ hη hd) h⟩

/-- The case distinction of Definitions 2.34 and 2.42: `η < sup_{σ<η} ϑτ(Δ+σ)` iff not a sup
point. -/
theorem lt_supBelow_iff : η < supBelow Ω Δ η ↔ ¬ IsSupPt Ω Δ η := by
  rw [← supBelow_le_iff L hΔ hη hd, not_le]

end Sup

/-! ### Lemma 2.30 -/

/-- **Lemma 2.30** (= 4.4 of [55]), for `1 < η`: for `α = ϑτ(Δ + η) ∈ Tτ`,
`η = sup_{σ<η} ϑτ(Δ + σ)` iff `η = ϑτ(Γ + ρ)` with `Γ > Δ` and `η > Δ*`. -/
theorem lemma_2_30 {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (hd : Δ + η < thetaLimSup Ω 1) (hT : TLim Ω 0 (Δ + η)) (h1 : 1 < η) :
    IsSupPt Ω Δ η ↔ ∃ Γ ρ, Ω 1 ∣ Γ ∧ ρ < Ω 1 ∧ Γ + ρ < thetaLimSup Ω 1 ∧ TLim Ω 0 (Γ + ρ) ∧
      η = thetaLim Ω 0 (Γ + ρ) ∧ Δ < Γ ∧ starLim Ω 0 Δ < η := by
  have hT1 := (dom0_iff L).1 hd
  have hΔT : TLim Ω 1 Δ := TLim_one_lvl L hΔ hη hT1.1
  have hdom : ∀ σ ≤ η, Δ + σ < thetaLimSup Ω 1 := fun σ hσ => dom0_le L hΔ hη hd hσ
  have hΔd : Δ < thetaLimSup Ω 1 := by simpa using hdom 0 zero_le
  have hη0 : (0 : Ordinal.{0}) < η := zero_lt_one.trans h1
  constructor
  · intro hsup
    have hP : IsPrincipal (· + ·) η := by
      intro a b ha hb
      have hs : max a b < η := max_lt ha hb
      have h2 := lt_thetaLim_add L hΔ (hs.trans hη) (hdom _ hs.le)
      exact (thetaLim_principal L 0 _ ((le_max_left a b).trans_lt h2)
        ((le_max_right a b).trans_lt h2)).trans_le (hsup _ hs)
    have hstrict : ∀ σ < η, thetaLim Ω 0 (Δ + σ) < η := fun σ hσ => by
      have hs1 : σ + 1 < η := hP hσ h1
      exact (thetaLim_add_lt L hΔ (Order.lt_add_one_iff.2 le_rfl) (hs1.trans hη)
        (hdom _ hs1.le)).trans_le (hsup _ hs1)
    have hτ : Ω 0 ≤ η := (Omega_le_thetaLim L 0 (Δ + 0)).trans (hsup 0 hη0)
    have hT0 : TLim Ω 0 η := TLim_zero_mod L hΔ hη hT
    obtain ⟨ξ, ⟨hξd, hξT, he⟩, -⟩ := TLim_principal_unique (m := 0) L hT0 hP hτ hη
    refine ⟨lvl Ω 0 ξ, ξ % Ω 1, lvl_dvd 0 ξ, mod_lt _ (L.pos 1).ne', ?_, ?_, ?_, ?_, ?_⟩
    · rw [lvl_add_mod0]; exact hξd
    · rw [lvl_add_mod0]; exact hξT
    · rw [lvl_add_mod0]; exact he
    · by_contra hle
      push Not at hle
      rcases lt_or_ge ξ (Δ + η) with hlt | hge
      · have key : η ≤ starLim Ω 0 ξ := by
          refine le_of_forall_lt fun σ hσ => ?_
          have hs : ξ - Δ < η := sub_lt_of_lt_add hlt hη0
          have hσ' : max σ (ξ - Δ) + 1 < η := hP (max_lt hσ hs) h1
          have hξlt : ξ < Δ + (max σ (ξ - Δ) + 1) :=
            (le_add_sub ξ Δ).trans_lt ((add_lt_add_iff_left Δ).2
              ((le_max_right σ (ξ - Δ)).trans_lt (Order.lt_add_one_iff.2 le_rfl)))
          have hd' := hdom _ hσ'.le
          have hθ : thetaLim Ω 0 (Δ + (max σ (ξ - Δ) + 1)) < thetaLim Ω 0 ξ := by
            rw [← he]; exact hstrict _ hσ'
          have h3 := thetaLim_le_starLim (m := 0) L hd' hξd hξlt hθ
          exact ((le_max_left σ (ξ - Δ)).trans_lt (Order.lt_add_one_iff.2 le_rfl)).trans
            ((lt_thetaLim_add L hΔ (hσ'.trans hη) hd').trans_le h3)
        have := starLim_lt_thetaLim (m := 0) L hξd
        rw [← he] at this
        exact absurd key (not_le.2 this)
      · have hlvl : lvl Ω 0 ξ = Δ := le_antisymm hle (by
          have := lvl_mono (Ω := Ω) (m := 0) hge
          rwa [(lvl_split0 L hΔ hη).1] at this)
        have hsplit := lvl_add_mod0 (Ω := Ω) ξ
        rw [hlvl] at hsplit
        have hρ : η ≤ ξ % Ω 1 := by
          have : Δ + η ≤ Δ + ξ % Ω 1 := by rw [hsplit]; exact hge
          exact (add_le_add_iff_left Δ).1 this
        have := mod_lt_thetaLim0 L hξd
        rw [← he] at this
        exact absurd hρ (not_le.2 this)
    · have := starLim_lt_thetaLim (m := 0) L hΔd
      refine this.trans ?_
      have h0 := hstrict 0 hη0
      rwa [add_zero] at h0
  · rintro ⟨Γ, ρ, hΓ, -, hd', -, he, hΔΓ, hstar⟩ σ hσ
    have hσ1 : σ < Ω 1 := hσ.trans hη
    have hlt : Δ + σ < Γ + ρ :=
      calc Δ + σ < Δ + Ω 1 := (add_lt_add_iff_left Δ).2 hσ1
        _ ≤ Γ := dvd_add_le hΔ hΓ hΔΓ
        _ ≤ Γ + ρ := le_self_add
    have hst : starLim Ω 0 (Δ + σ) < thetaLim Ω 0 (Γ + ρ) := by
      rw [← he]; exact (starLim_add_low L hΔT hσ1).trans_lt (max_lt hstar hσ)
    rw [he]
    exact (thetaLim_lt_of_lt (m := 0) L (hdom σ hσ.le) hd' hlt hst).le

/-- The excluded case of Lemma 2.30 is a genuine exception: for `τ = 1`, `Δ = 0`, `η = 1`
we have `1 = sup_{σ<1} ϑτ(σ) = ϑτ(0)`, but `1` is not of the form `ϑτ(Γ + ρ)` with `Γ > 0`. -/
theorem lemma_2_30_exception (h0 : Ω 0 = 1) :
    IsSupPt Ω 0 1 ∧ ¬ ∃ Γ ρ, Ω 1 ∣ Γ ∧ ρ < Ω 1 ∧ Γ + ρ < thetaLimSup Ω 1 ∧
      (1 : Ordinal.{0}) = thetaLim Ω 0 (Γ + ρ) ∧ 0 < Γ := by
  refine ⟨fun σ hσ => ?_, ?_⟩
  · rw [Order.lt_one_iff.1 hσ, add_zero, thetaLim_zero L, h0]
  · rintro ⟨Γ, ρ, ⟨q, rfl⟩, -, hd, he, hΓ⟩
    have hq : 0 < q := by
      rcases (zero_le : (0 : Ordinal.{0}) ≤ q).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hΓ; exact absurd hΓ (lt_irrefl _)
    have hle : Ω 1 ≤ Ω 1 * q + ρ := (Ordinal.le_mul_left (Ω 1) hq).trans le_self_add
    have := ((thetaLim_epsilon_iff (m := 0) L hd).2 hle).2
    rw [← he, h0] at this
    exact lt_irrefl _ this

end Level0

/-! ### The split `η =NF η' + η₀` (end of the additive normal form) -/

/-- `η =NF η' + η₀` with `η₀ = end(η) ∈ P`: `η₀` is additively principal, nonzero, and divides
`η'` (i.e. `η' = 0` or every summand of `η'` is `≥ η₀`). -/
def IsLastSplit (η' η₀ η : Ordinal.{0}) : Prop :=
  η = η' + η₀ ∧ IsPrincipal (· + ·) η₀ ∧ η₀ ≠ 0 ∧ η₀ ∣ η'

theorem exists_lastSplit : ∀ η : Ordinal.{0}, η ≠ 0 →
    ∃ p : Ordinal.{0} × Ordinal.{0}, IsLastSplit p.1 p.2 η := by
  intro η
  induction η using WellFoundedLT.induction with
  | _ η IH => ?_
  intro hη
  have hD : ω ^ log ω η ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hdm := div_add_mod η (ω ^ log ω η)
  by_cases hr : η % ω ^ log ω η = 0
  · have hc : η / ω ^ log ω η < ω := by
      refine (lt_mul_iff_div_lt hD).1 ?_
      rw [← opow_succ]; exact lt_opow_succ_log_self one_lt_omega0 η
    obtain ⟨n, hn⟩ := lt_omega0.1 hc
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [hr, hn, Nat.cast_zero, mul_zero, zero_add] at hdm
      exact hη hdm.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    refine ⟨(ω ^ log ω η * k, ω ^ log ω η), ?_, isPrincipal_add_omega0_opow _, hD,
      dvd_mul_right _ _⟩
    show η = ω ^ log ω η * k + ω ^ log ω η
    rw [← mul_add_one]
    rw [hr, add_zero, hn, Nat.cast_succ] at hdm
    exact hdm.symm
  · have hrlt : η % ω ^ log ω η < η := (mod_lt η hD).trans_le (opow_log_le_self ω hη)
    obtain ⟨p, h1, h2, h3, h4⟩ := IH _ hrlt hr
    obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 h2).resolve_left h3
    have hf' : ω ^ f = p.2 := hf
    have hfe : f < log ω η := by
      have : ω ^ f < ω ^ log ω η := by
        rw [hf']; exact (le_add_self.trans_eq h1.symm).trans_lt (mod_lt η hD)
      exact (opow_lt_opow_iff_right one_lt_omega0).1 this
    refine ⟨(ω ^ log ω η * (η / ω ^ log ω η) + p.1, p.2), ?_, h2, h3, ?_⟩
    · show η = ω ^ log ω η * (η / ω ^ log ω η) + p.1 + p.2
      rw [add_assoc, ← h1, hdm]
    · show p.2 ∣ ω ^ log ω η * (η / ω ^ log ω η) + p.1
      have hx : p.2 ∣ ω ^ log ω η * (η / ω ^ log ω η) := by
        refine dvd_mul_of_dvd_left ?_ _
        rw [← hf']; exact opow_dvd_opow ω hfe.le
      obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := h4
      exact ⟨x + y, by rw [mul_add, ← hx, ← hy]⟩

/-- The NF split of `η` (junk `(0, 0)` for `η = 0`). -/
noncomputable def lastSplit (η : Ordinal.{0}) : Ordinal.{0} × Ordinal.{0} := by
  classical
  exact if h : ∃ p : Ordinal.{0} × Ordinal.{0}, IsLastSplit p.1 p.2 η then Classical.choose h
    else (0, 0)

theorem lastSplit_spec {η : Ordinal.{0}} (hη : η ≠ 0) :
    IsLastSplit (lastSplit η).1 (lastSplit η).2 η := by
  have h := exists_lastSplit η hη
  unfold lastSplit
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- `ω^e` is still a summand after appending `b < ω^(e+1)`. -/
theorem summand_add_left {e a b : Ordinal.{0}} (h : Summand e a) (hb : b < ω ^ (e + 1)) :
    Summand e (a + b) := by
  unfold Summand at h ⊢
  have hD : ω ^ (e + 1) ≠ 0 := opow_ne_zero _ omega0_ne_zero
  have hr : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt _ hD
  have key : (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
    conv_lhs => rw [← div_add_mod a (ω ^ (e + 1)), add_assoc]
    rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hb)]
  rw [key]; exact h.trans le_self_add

/-- A principal `p ∣ x` lies below `ω^(e+1)` for every summand `ω^e` of `x`. -/
theorem lt_of_dvd_summand {e x p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (hd : p ∣ x) (h : Summand e x) : p < ω ^ (e + 1) := by
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP).resolve_left h0
  have hf' : ω ^ f = p := hf
  by_contra hge
  have hle : e + 1 ≤ f := (opow_le_opow_iff_right one_lt_omega0).1 (hf'.symm ▸ not_lt.1 hge)
  have hdvd : ω ^ (e + 1) ∣ x := (opow_dvd_opow ω hle).trans (hf' ▸ hd)
  unfold Summand at h
  rw [dvd_iff_mod_eq_zero.1 hdvd] at h
  exact absurd h (not_le.2 (opow_pos _ omega0_pos))

theorem summand_add_of_dvd {e x p : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (hd : p ∣ x) (h : Summand e x) : Summand e (x + p) :=
  summand_add_left h (lt_of_dvd_summand hP h0 hd h)

/-- The summands of `η'` are summands of `η = η' + η₀`. -/
theorem IsLastSplit.summand {η' η₀ η e : Ordinal.{0}} (h : IsLastSplit η' η₀ η)
    (he : Summand e η') : Summand e η := by
  rw [h.1]; exact summand_add_of_dvd h.2.1 h.2.2.1 h.2.2.2 he

theorem IsLastSplit.lt {η' η₀ η : Ordinal.{0}} (h : IsLastSplit η' η₀ η) : η' < η := by
  rw [h.1]
  exact lt_add_of_pos_right η' (pos_iff_ne_zero.2 h.2.2.1)

theorem IsLastSplit.le_pre {η' η₀ η : Ordinal.{0}} (h : IsLastSplit η' η₀ η) (hne : η' ≠ 0) :
    η₀ ≤ η' := le_of_dvd hne h.2.2.2

/-! ### Definition 2.34: `ᾱ` -/

/-- `Δ` of `α = ϑτ(Δ + η)`. -/
noncomputable def argD (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := lvl Ω 0 (arg0 Ω α)
/-- `η` of `α = ϑτ(Δ + η)`. -/
noncomputable def argE (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := arg0 Ω α % Ω 1
/-- `η'` of `η =NF η' + η₀`. -/
noncomputable def preE (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := (lastSplit (argE Ω α)).1
/-- `η₀ = end(η)`. -/
noncomputable def endE (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := (lastSplit (argE Ω α)).2

/-- The first case of Definition 2.34: `η = η' + η₀` (so `η ≠ 0`) and either `η₀ = 1` or
`η' < sup_{σ<η'} ϑτ(Δ+σ)` (i.e. `η'` is not a sup point, `lt_supBelow_iff`). -/
def BarFirst (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Prop :=
  argE Ω α ≠ 0 ∧ (endE Ω α = 1 ∨ ¬ IsSupPt Ω (argD Ω α) (preE Ω α))

/-- **Definition 2.34** (= 5.1 of [16]): `ᾱ := ϑτ(Δ + η')` in the first case, else `αₙ₋₁`. -/
noncomputable def bar (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if BarFirst Ω α then thetaLim Ω 0 (argD Ω α + preE Ω α) else loc Ω α (locLen Ω α - 1)

theorem bar_of_first {α : Ordinal.{0}} (h : BarFirst Ω α) :
    bar Ω α = thetaLim Ω 0 (argD Ω α + preE Ω α) := by
  unfold bar; rw [if_pos h]

theorem bar_of_not_first {α : Ordinal.{0}} (h : ¬ BarFirst Ω α) :
    bar Ω α = loc Ω α (locLen Ω α - 1) := by
  unfold bar; rw [if_neg h]

theorem isSupPt_zero (Δ : Ordinal.{0}) : IsSupPt Ω Δ 0 := fun _ hσ => absurd hσ (not_lt_zero0 _)

theorem BarFirst.split {α : Ordinal.{0}} (h : BarFirst Ω α) :
    IsLastSplit (preE Ω α) (endE Ω α) (argE Ω α) := lastSplit_spec h.1

/-- In the first case, `η' = 0` forces `η₀ = 1`. -/
theorem BarFirst.end_eq_one {α : Ordinal.{0}} (h : BarFirst Ω α) (h0 : preE Ω α = 0) :
    endE Ω α = 1 :=
  h.2.resolve_right fun h' => h' (h0 ▸ isSupPt_zero _)

section Bar

variable (L : Ladder Ω)
include L

omit L in
theorem argD_add_argE (α : Ordinal.{0}) : argD Ω α + argE Ω α = arg0 Ω α := lvl_add_mod0 _

theorem one_le_Omega0 : (1 : Ordinal.{0}) ≤ Ω 0 := Order.one_le_iff_pos.2 (L.pos 0)

theorem isTheta0_Omega0 : IsTheta0 Ω (Ω 0) := by
  refine ⟨?_, L.principal 0, le_rfl, L.lt_succ 0⟩
  rw [← thetaLim_zero L 0]
  exact TLim.high le_rfl (L.pos _) (TLim.lowΩ (L.pos 0))

theorem loc_isTheta0' {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (i : ℕ) : IsTheta0 Ω (loc Ω α i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact isTheta0_Omega0 L
  · exact loc_isTheta0 L hα hi

theorem one_le_locLen {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) : 1 ≤ locLen Ω α := by
  by_contra h
  have h0 : locLen Ω α = 0 := by omega
  have := loc_locLen L hα
  rw [h0, loc_zero] at this
  exact absurd this hτ.ne

omit L in
theorem locLen_Omega0 : locLen Ω (Ω 0) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show loc Ω (Ω 0) 0 = Ω 0 from rfl))

theorem arg0_Omega0 : arg0 Ω (Ω 0) = 0 := by
  have h := arg0_thetaLim L (Omega_lt_thetaLimSup L 0 |>.trans_le' (L.pos 1).le)
  rwa [thetaLim_zero L] at h

/-- `τ̄ = τ`: the iteration of `·̄` is stationary at `τ`. -/
theorem bar_Omega0 : bar Ω (Ω 0) = Ω 0 := by
  have hnf : ¬ BarFirst Ω (Ω 0) := fun h => h.1 (by unfold argE; rw [arg0_Omega0 L, zero_mod])
  rw [bar_of_not_first hnf, locLen_Omega0]
  rfl

/-- Data of `α = ϑτ(Δ + η)` in the first case of Definition 2.34. -/
theorem first_data {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (h : BarFirst Ω α) :
    Ω 1 ∣ argD Ω α ∧ argE Ω α < Ω 1 ∧ argD Ω α + argE Ω α < thetaLimSup Ω 1 ∧
      TLim Ω 0 (argD Ω α + argE Ω α) ∧ thetaLim Ω 0 (argD Ω α + argE Ω α) = α ∧
      preE Ω α < Ω 1 ∧ argD Ω α + preE Ω α < thetaLimSup Ω 1 ∧
      TLim Ω 0 (argD Ω α + preE Ω α) := by
  obtain ⟨hd, hT, he⟩ := hα.spec L
  have hsp := h.split
  have hΔ : Ω 1 ∣ argD Ω α := lvl_dvd 0 _
  have hη : argE Ω α < Ω 1 := mod_lt _ (L.pos 1).ne'
  rw [← argD_add_argE α] at hd hT he
  have hη' : preE Ω α < Ω 1 := hsp.lt.trans hη
  have hd' : argD Ω α + preE Ω α < thetaLimSup Ω 1 := dom0_le L hΔ hη hd hsp.lt.le
  have hT' : TLim Ω 0 (argD Ω α + preE Ω α) :=
    TLim.add (TLim_zero_lvl L hΔ hη hT)
      (TLim_of_summands_subset L (TLim_zero_mod L hΔ hη hT) fun _ he' => hsp.summand he')
  exact ⟨hΔ, hη, hd, hT, he, hη', hd', hT'⟩

theorem bar_lt {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) : bar Ω α < α := by
  by_cases h : BarFirst Ω α
  · obtain ⟨hΔ, hη, hd, -, he, -, -, -⟩ := first_data L hα h
    rw [bar_of_first h]
    conv_rhs => rw [← he]
    exact thetaLim_add_lt L hΔ h.split.lt hη hd
  · rw [bar_of_not_first h]
    have h1 := one_le_locLen L hα hτ
    have := loc_strictMono L hα (show locLen Ω α - 1 < locLen Ω α by omega) le_rfl
    rwa [loc_locLen L hα] at this

theorem bar_isTheta0 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : IsTheta0 Ω (bar Ω α) := by
  by_cases h : BarFirst Ω α
  · obtain ⟨-, -, -, -, -, -, hd', hT'⟩ := first_data L hα h
    rw [bar_of_first h]
    exact ⟨TLim.high le_rfl ((dom0_iff L).1 hd').2 hT', thetaLim_principal L 0 _,
      Omega_le_thetaLim L 0 _, thetaLim_lt L hd'⟩
  · rw [bar_of_not_first h]; exact loc_isTheta0' L hα _

theorem Omega_le_bar {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : Ω 0 ≤ bar Ω α :=
  (bar_isTheta0 L hα).2.2.1

/-! ### Lemma 2.36 -/

/-- **Lemma 2.36**, core: if `β ∈ Pτ(α)` and `αᵢ ∈ Pτ(β)` (`1 ≤ i ≤ n`), the τ-localization of `β`
starts with `α₀, …, αᵢ`. -/
theorem loc_prefix_of_sub {α β : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : β ∈ PSet Ω 0 0 α)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ locLen Ω α) (hαi : loc Ω α i ∈ PSet Ω 0 0 β) :
    i ≤ locLen Ω β ∧ ∀ j ≤ i, loc Ω β j = loc Ω α j := by
  have hβT := IsTheta0.of_PSet L hα.1 hβ
  have hsub : ∀ γ ∈ PSet Ω 0 0 β, γ ∈ PSet Ω 0 0 α := fun γ hγ => ⟨hγ.1.trans hβ.1, hγ.2⟩
  have hmemβ : ∀ j, 1 ≤ j → j ≤ i → loc Ω α j ∈ PSet Ω 0 0 β := by
    intro j hj1 hji
    have h := loc_mem_PSet L (loc_isTheta0 L hα hi1) hj1
    rw [(loc_loc L hα hi).2 j hji] at h
    exact ⟨h.1.trans hαi.1, h.2⟩
  have hαiβ : loc Ω α i ≤ β := PSet_le_self L hβT hαi
  have hagree : ∀ j ≤ i, loc Ω β j = loc Ω α j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := ih (by omega)
      have hjlt : loc Ω α j < β := (loc_strictMono L hα (by omega) hi).trans_le hαiβ
      have hlt : loc Ω β j < β := by rw [hj']; exact hjlt
      rw [loc_succ_of_lt hlt, hj']
      have hjα : loc Ω α j < α := loc_lt_of_lt_locLen L hα (by omega)
      have e := loc_succ_of_lt hjα
      have sα := locNext_spec L hα hjα
      have sβ := locNext_spec L hβT hjlt
      have h1 : arg0 Ω (loc Ω α (j + 1)) ≤ arg0 Ω (locNext Ω β (loc Ω α j)) :=
        sβ.2.2 _ (hmemβ (j + 1) (by omega) hj) (by rw [e]; exact sα.2.1)
      have h2 : arg0 Ω (locNext Ω β (loc Ω α j)) ≤ arg0 Ω (loc Ω α (j + 1)) := by
        rw [e]; exact sα.2.2 _ (hsub _ sβ.1) sβ.2.1
      exact eq_of_arg0_eq L (IsTheta0.of_PSet L hβT.1 sβ.1) (loc_isTheta0 L hα (by omega))
        (le_antisymm h2 h1)
  refine ⟨?_, hagree⟩
  by_contra hcon
  have hlt : locLen Ω β < i := not_le.1 hcon
  have h1 := loc_locLen L hβT
  rw [hagree _ hlt.le] at h1
  exact absurd (h1 ▸ loc_strictMono L hα hlt hi) (not_lt.2 hαiβ)

/-- Sandwich: a common prefix of the localizations of `β ≤ α` is a prefix of the localization of
every `ϑτ`-term `γ ∈ [β, α]` (from Lemma 2.35). -/
theorem loc_prefix_between {β γ α : Ordinal.{0}} (hβ : IsTheta0 Ω β) (hγ : IsTheta0 Ω γ)
    (hα : IsTheta0 Ω α) (hβγ : β ≤ γ) (hγα : γ ≤ α) {i : ℕ} (hiβ : i ≤ locLen Ω β)
    (hiα : i ≤ locLen Ω α) (hagree : ∀ j ≤ i, loc Ω β j = loc Ω α j) :
    i ≤ locLen Ω γ ∧ ∀ j ≤ i, loc Ω γ j = loc Ω α j := by
  rcases hβγ.lt_or_eq with hβγ | rfl
  · rcases hγα.lt_or_eq with hγα | rfl
    · have hl1 := loc_lex L hβ hγ hβγ
      have hl2 := loc_lex L hγ hα hγα
      suffices H : ∀ j ≤ i, j ≤ locLen Ω γ ∧ ∀ j' ≤ j, loc Ω γ j' = loc Ω α j' from
        ⟨(H i le_rfl).1, (H i le_rfl).2⟩
      intro j hj
      induction j with
      | zero => exact ⟨Nat.zero_le _, fun j' hj' => by rw [Nat.eq_zero_of_le_zero hj']; rfl⟩
      | succ j ih =>
        obtain ⟨ihlen, ihagree⟩ := ih (by omega)
        have key : j + 1 ≤ locLen Ω γ ∧ loc Ω γ (j + 1) = loc Ω α (j + 1) := by
          rcases hl1 with ⟨hlen, hpre⟩ | ⟨k, -, -, hkγ, hbelow, hklt⟩
          · exact ⟨by omega, by rw [← hpre _ (by omega), hagree _ hj]⟩
          · rcases lt_trichotomy k (j + 1) with hk | rfl | hk
            · exfalso
              rw [hagree k (by omega), ihagree k (by omega)] at hklt
              exact lt_irrefl _ hklt
            · exfalso
              rw [hagree _ hj] at hklt
              rcases hl2 with ⟨hlen2, hpre2⟩ | ⟨k', -, hk'γ, -, hbelow2, hklt2⟩
              · rw [hpre2 _ hkγ] at hklt; exact lt_irrefl _ hklt
              · rcases lt_trichotomy k' (j + 1) with hk' | rfl | hk'
                · rw [ihagree k' (by omega)] at hklt2; exact lt_irrefl _ hklt2
                · exact lt_asymm hklt hklt2
                · rw [hbelow2 _ hk'] at hklt; exact lt_irrefl _ hklt
            · exact ⟨by omega, by rw [← hbelow _ hk, hagree _ hj]⟩
        refine ⟨key.1, fun j' hj' => ?_⟩
        rcases (Nat.lt_or_eq_of_le hj') with h | rfl
        · exact ihagree j' (by omega)
        · exact key.2
    · exact ⟨hiα, fun _ _ => rfl⟩
  · exact ⟨hiβ, hagree⟩

/-- **Lemma 2.36** (= 5.3 of [16]): let `β ∈ Pτ(α)` and `αᵢ ∈ Pτ(β)` (or `i = 0`).  Then
`(α₀, …, αᵢ)` is an initial segment of the τ-localization of every `ϑτ`-term `γ ∈ [β, α]`. -/
theorem lemma_2_36 {α β γ : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : β ∈ PSet Ω 0 0 α) {i : ℕ}
    (hi : i ≤ locLen Ω α) (hαi : i = 0 ∨ loc Ω α i ∈ PSet Ω 0 0 β) (hγ : IsTheta0 Ω γ)
    (h1 : β ≤ γ) (h2 : γ ≤ α) : i ≤ locLen Ω γ ∧ ∀ j ≤ i, loc Ω γ j = loc Ω α j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · exact ⟨Nat.zero_le _, fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; rfl⟩
  · have hαi' := hαi.resolve_left (by omega)
    obtain ⟨hlen, hpre⟩ := loc_prefix_of_sub L hα hβ hi1 hi hαi'
    exact loc_prefix_between L (IsTheta0.of_PSet L hα.1 hβ) hγ hα h1 h2 hlen hi hpre

/-- Lemma 2.36 with Wilken's hypothesis `β ∈ Pτ(ξ)` for `α = ϑτ(ξ)`. -/
theorem lemma_2_36' {α β γ : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : β ∈ PSet Ω 0 0 (arg0 Ω α))
    {i : ℕ} (hi : i ≤ locLen Ω α) (hαi : i = 0 ∨ loc Ω α i ∈ PSet Ω 0 0 β)
    (hγ : IsTheta0 Ω γ) (h1 : β ≤ γ) (h2 : γ ≤ α) :
    i ≤ locLen Ω γ ∧ ∀ j ≤ i, loc Ω γ j = loc Ω α j := by
  obtain ⟨hd, -, he⟩ := hα.spec L
  have hβα : β ∈ PSet Ω 0 0 α := by
    refine ⟨?_, hβ.2⟩
    have := Sub.app (k := 0) le_rfl hd hβ.1
    rwa [he] at this
  exact lemma_2_36 L hα hβα hi hαi hγ h1 h2

/-! ### Lemma 2.37 -/

/-- In the first case of Definition 2.34: `η' < ᾱ`, `Δ* < ᾱ` and `η₀ ≤ ᾱ`. -/
theorem first_bounds {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (h : BarFirst Ω α) :
    preE Ω α < bar Ω α ∧ starLim Ω 0 (argD Ω α) < bar Ω α ∧ endE Ω α ≤ bar Ω α := by
  obtain ⟨hΔ, -, -, -, -, hη', hd', -⟩ := first_data L hα h
  have hsp := h.split
  rw [bar_of_first h]
  have h1 : preE Ω α < thetaLim Ω 0 (argD Ω α + preE Ω α) := lt_thetaLim_add L hΔ hη' hd'
  refine ⟨h1, ?_, ?_⟩
  · exact (starLim_Delta_le L hΔ hη' ((dom0_iff L).1 hd').1).trans_lt
      (starLim_lt_thetaLim (m := 0) L hd')
  · by_cases h0 : preE Ω α = 0
    · rw [h.end_eq_one h0]
      exact (one_le_Omega0 L).trans (Omega_le_thetaLim L 0 _)
    · exact (hsp.le_pre h0).trans h1.le

/-- **Lemma 2.37** (= 5.4 of [16]): for `α ∈ (τ, τ^∞) ∩ P` with localization `(α₀, …, αₙ)`,
either `ᾱ = αₙ₋₁` (so its localization is `(α₀, …, αₙ₋₁)` by Lemma 2.33(c)), or
`αₙ₋₁ < ᾱ`, `ᾱ ∉ Pτ(α)`, and the localization of `ᾱ` is `(α₀, …, αₙ₋₁, ᾱ)`. -/
theorem lemma_2_37 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) :
    bar Ω α = loc Ω α (locLen Ω α - 1) ∨
      (loc Ω α (locLen Ω α - 1) < bar Ω α ∧ bar Ω α ∉ PSet Ω 0 0 α ∧
        locLen Ω (bar Ω α) = locLen Ω α ∧
        ∀ j < locLen Ω α, loc Ω (bar Ω α) j = loc Ω α j) := by
  by_cases h : BarFirst Ω α
  swap
  · exact Or.inl (bar_of_not_first h)
  obtain ⟨hΔ, hη, -, -, -, hη', hd', -⟩ := first_data L hα h
  have hsp := h.split
  obtain ⟨hb1, hb2, hb3⟩ := first_bounds L hα h
  have hn1 : 1 ≤ locLen Ω α := one_le_locLen L hα hτ
  have hbe : bar Ω α = thetaLim Ω 0 (argD Ω α + preE Ω α) := bar_of_first h
  have hbα : bar Ω α < α := bar_lt L hα hτ
  have hbT : IsTheta0 Ω (bar Ω α) := bar_isTheta0 L hα
  have haT : IsTheta0 Ω (loc Ω α (locLen Ω α - 1)) := loc_isTheta0' L hα _
  have hξeq : arg0 Ω α = (argD Ω α + preE Ω α) + endE Ω α := by
    rw [add_assoc, ← hsp.1, argD_add_argE]
  have hη0lt : endE Ω α < Ω 1 := (le_add_self.trans_eq hsp.1.symm).trans_lt hη
  have hη0T : TLim Ω 1 (endE Ω α) := TLim.lowΩ hη0lt
  have hpreT1 : TLim Ω 1 (argD Ω α + preE Ω α) := ((dom0_iff L).1 hd').1
  obtain ⟨hdα, -, heα⟩ := hα.spec L
  -- Step 1: `αₙ₋₁ ≤ ᾱ`
  have hab : loc Ω α (locLen Ω α - 1) ≤ bar Ω α := by
    rcases Nat.eq_zero_or_pos (locLen Ω α - 1) with h0 | hpos
    · rw [h0, loc_zero]; exact Omega_le_bar L hα
    · have haP := loc_mem_PSet L hα hpos
      have haα : loc Ω α (locLen Ω α - 1) < α := loc_lt_of_lt_locLen L hα (by omega)
      have hs : Sub Ω 0 (loc Ω α (locLen Ω α - 1)) (thetaLim Ω 0 (arg0 Ω α)) := by
        rw [heα]; exact haP.1
      rcases Sub.app_cases L hs hdα with e | ⟨-, hs'⟩
      · exact absurd (e.trans heα) haα.ne
      · have h1 := le_starLim_of_P (m := 0) L hs' haP.2.1 haP.2.2.1 haP.2.2.2
          ((dom0_iff L).1 hdα).1
        rw [hξeq] at h1
        refine h1.trans ((starLim_add_le (m := 0) L hpreT1 hη0T).trans (max_le ?_ ?_))
        · exact (starLim_add_low L (TLim_one_lvl L hΔ hη' hpreT1) hη').trans
            (max_le hb2.le hb1.le)
        · exact (starLim_le_self (m := 0) L hη0T hη0lt).trans hb3
  rcases hab.lt_or_eq with hab | hab
  swap
  · exact Or.inl hab.symm
  right
  have hη0b : endE Ω α < bar Ω α := by
    by_cases h0 : preE Ω α = 0
    · rw [h.end_eq_one h0]
      exact ((one_le_Omega0 L).trans haT.2.2.1).trans_lt hab
    · exact (hsp.le_pre h0).trans_lt hb1
  have hstarb : starLim Ω 0 (argD Ω α + preE Ω α) < bar Ω α := by
    rw [hbe]; exact starLim_lt_thetaLim (m := 0) L hd'
  -- Step 2: `ᾱ ∉ Pτ(α)`
  have hnotP : bar Ω α ∉ PSet Ω 0 0 α := by
    intro hbP
    have hs : Sub Ω 0 (bar Ω α) (thetaLim Ω 0 (arg0 Ω α)) := by rw [heα]; exact hbP.1
    rcases Sub.app_cases L hs hdα with e | ⟨-, hs'⟩
    · exact absurd (e.trans heα) hbα.ne
    · rw [hξeq] at hs'
      rcases Sub.add_cases L hs' with e | hs1 | hs2
      · have hP : IsPrincipal (· + ·) ((argD Ω α + preE Ω α) + endE Ω α) := by
          rw [← e]; exact hbT.2.1
        rcases principal_add_cases hP with e2 | e2
        · rw [e2] at e
          have hΔ0 : argD Ω α = 0 := by
            by_contra hne
            exact absurd ((le_of_dvd hne hΔ).trans (le_self_add.trans_eq e.symm))
              (not_le.2 hbT.2.2.2)
          rw [hΔ0, zero_add] at e
          exact absurd e hb1.ne'
        · rw [e2] at e
          exact absurd e hη0b.ne'
      · have := le_starLim_of_P (m := 0) L hs1 hbP.2.1 hbP.2.2.1 hbP.2.2.2 hpreT1
        exact lt_irrefl _ (this.trans_lt hstarb)
      · have := (le_starLim_of_P (m := 0) L hs2 hbP.2.1 hbP.2.2.1 hbP.2.2.2 hη0T).trans
          (starLim_le_self (m := 0) L hη0T hη0lt)
        exact absurd this (not_le.2 hη0b)
  -- Step 3: the localization of `ᾱ`
  have hloca := loc_loc L hα (i := locLen Ω α - 1) (by omega)
  obtain ⟨hlenb, hpreb⟩ := loc_prefix_between L haT hbT hα hab.le hbα.le (i := locLen Ω α - 1)
    hloca.1.ge (by omega) hloca.2
  have hbn1 : loc Ω (bar Ω α) (locLen Ω α - 1) = loc Ω α (locLen Ω α - 1) := hpreb _ le_rfl
  have hlt : loc Ω (bar Ω α) (locLen Ω α - 1) < bar Ω α := by rw [hbn1]; exact hab
  have hkey : locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1)) = bar Ω α := by
    have sb := locNext_spec L hbT hab
    by_contra hcb
    have hcb' : locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1)) < bar Ω α :=
      lt_of_le_of_ne (PSet_le_self L hbT sb.1) hcb
    obtain ⟨hcd, -, hce⟩ := (IsTheta0.of_PSet L hbT.1 sb.1).spec L
    have hn' : locLen Ω α - 1 + 1 = locLen Ω α := by omega
    have hgap : arg0 Ω (locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1))) < arg0 Ω α := by
      have := loc_gap L hα (i := locLen Ω α - 1) (by omega) hcd (by rw [hce]; exact sb.2.1)
        (by rw [hce, hn', loc_locLen L hα]; exact hcb'.trans hbα)
      rwa [hn', loc_locLen L hα] at this
    have hcarg : arg0 Ω (locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1))) <
        argD Ω α + preE Ω α := by
      by_contra hge
      push Not at hge
      have hΔle : argD Ω α ≤ arg0 Ω (locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1))) :=
        le_self_add.trans hge
      have hsplit := Ordinal.add_sub_cancel_of_le hΔle
      have h1 : preE Ω α ≤
          arg0 Ω (locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1))) - argD Ω α := by
        refine (add_le_add_iff_left (argD Ω α)).1 ?_
        rw [hsplit]; exact hge
      have h2 : arg0 Ω (locNext Ω (bar Ω α) (loc Ω α (locLen Ω α - 1))) - argD Ω α <
          argE Ω α := by
        refine (add_lt_add_iff_left (argD Ω α)).1 ?_
        rw [hsplit, argD_add_argE]; exact hgap
      have h3 := thetaLim_add_le L hΔ h1 (h2.trans hη) (by rw [hsplit]; exact hcd)
      rw [hsplit, hce, ← hbe] at h3
      exact absurd h3 (not_le.2 hcb')
    have hmax := sb.2.2 _ hbT.self_mem hab
    rw [hbe, arg0_thetaLim L hd', ← hbe] at hmax
    exact absurd hmax (not_le.2 hcarg)
  have hlocn : loc Ω (bar Ω α) (locLen Ω α) = bar Ω α := by
    have e1 : locLen Ω α = locLen Ω α - 1 + 1 := by omega
    conv_lhs => rw [e1]
    rw [loc_succ_of_lt hlt, hbn1]; exact hkey
  have hlen : locLen Ω (bar Ω α) = locLen Ω α := by
    refine le_antisymm (Nat.sInf_le hlocn) ?_
    by_contra hcon
    have e : locLen Ω (bar Ω α) = locLen Ω α - 1 := by omega
    have h2 := loc_locLen L hbT
    rw [e, hbn1] at h2
    exact absurd h2 hab.ne
  exact ⟨hab, hnotP, hlen, fun j hj => hpreb j (by omega)⟩

/-- The first case of Lemma 2.37 is the one where `ᾱ ∈ Pτ(α)` (or `ᾱ = τ`). -/
theorem lemma_2_37_mem {α : Ordinal.{0}} (hα : IsTheta0 Ω α)
    (h : bar Ω α = loc Ω α (locLen Ω α - 1)) : bar Ω α = Ω 0 ∨ bar Ω α ∈ PSet Ω 0 0 α := by
  rw [h]
  rcases (loc_mem L hα (locLen Ω α - 1)).2 with h0 | h1
  · left; rw [h0]; rfl
  · exact Or.inr h1

omit L in
/-- A summand of a nonzero ordinal: its leading one, `ω^(log ω x)`. -/
theorem summand_log {x : Ordinal.{0}} (hx : x ≠ 0) : Summand (log ω x) x := by
  unfold Summand
  rw [← Order.succ_eq_add_one, mod_eq_of_lt (lt_opow_succ_log_self one_lt_omega0 x)]
  exact opow_log_le_self ω hx

/-- **Lemma 2.37**, last claim, for `τ ≠ 1`: in the second case, for `α = ϑτ(Δ + η)` and
`ᾱ = ϑτ(Γ + ρ)`, `(Δ + η)* = (Γ + ρ)*`.  (For `τ = 1` it fails: see
`lemma_2_37_star_exception`.) -/
theorem lemma_2_37_star {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (h1 : 1 < Ω 0)
    (hcase : loc Ω α (locLen Ω α - 1) < bar Ω α) :
    starLim Ω 0 (arg0 Ω α) = starLim Ω 0 (arg0 Ω (bar Ω α)) := by
  have h : BarFirst Ω α := by
    by_contra hn
    rw [bar_of_not_first hn] at hcase; exact lt_irrefl _ hcase
  obtain ⟨hΔ, hη, hd, -, -, hη', hd', -⟩ := first_data L hα h
  have hsp := h.split
  have hξeq : arg0 Ω α = (argD Ω α + preE Ω α) + endE Ω α := by
    rw [add_assoc, ← hsp.1, argD_add_argE]
  have hη0lt : endE Ω α < Ω 1 := (le_add_self.trans_eq hsp.1.symm).trans_lt hη
  have hη0T : TLim Ω 1 (endE Ω α) := TLim.lowΩ hη0lt
  have hpreT1 : TLim Ω 1 (argD Ω α + preE Ω α) := ((dom0_iff L).1 hd').1
  have hξT : TLim Ω 1 (arg0 Ω α) := ((dom0_iff L).1 (hα.spec L).1).1
  rw [bar_of_first h, arg0_thetaLim L hd']
  -- `η₀ ∣ Δ + η'`
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hsp.2.1).resolve_left hsp.2.2.1
  have hf' : ω ^ f = endE Ω α := hf
  have hdvd : endE Ω α ∣ argD Ω α + preE Ω α := by
    obtain ⟨o, ho⟩ := Ladder.eq_opow L 1
    have hfo : f ≤ o := by
      refine ((opow_lt_opow_iff_right one_lt_omega0).1 ?_).le
      rw [hf', ho]; exact hη0lt
    have h1' : endE Ω α ∣ Ω 1 := by rw [← hf', ← ho]; exact opow_dvd_opow ω hfo
    obtain ⟨x, hx⟩ := h1'.trans hΔ
    obtain ⟨y, hy⟩ := hsp.2.2.2
    exact ⟨x + y, by rw [mul_add, ← hx, ← hy]⟩
  refine le_antisymm ?_ ?_
  · rw [hξeq]
    refine (starLim_add_le (m := 0) L hpreT1 hη0T).trans (max_le le_rfl ?_)
    rcases starLim_mem (m := 0) L hη0T with h0 | hmem
    · rw [h0]; exact zero_le
    · have hγle : starLim Ω 0 (endE Ω α) ≤ endE Ω α := Sub.le_of_lt_Omega L hmem.1 hη0lt
      have hne1 : endE Ω α ≠ 1 := fun e =>
        absurd (hmem.2.2.1.trans (hγle.trans_eq e)) (not_le.2 h1)
      have hns : ¬ IsSupPt Ω (argD Ω α) (preE Ω α) := h.2.resolve_left hne1
      have hpre0 : preE Ω α ≠ 0 := fun e => hns (e ▸ isSupPt_zero _)
      have hsum : Summand (log ω (preE Ω α)) (preE Ω α) := summand_log hpre0
      have hlead : endE Ω α ≤ ω ^ log ω (preE Ω α) := by
        have := lt_of_dvd_summand hsp.2.1 hsp.2.2.1 hsp.2.2.2 hsum
        rw [← hf'] at this ⊢
        exact (opow_le_opow_iff_right one_lt_omega0).2
          (Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 this))
      have hsum' : Summand (log ω (preE Ω α)) (argD Ω α + preE Ω α) := by
        refine (summand_split L (m := 1)).2 ?_
        show Summand _ ((argD Ω α + preE Ω α) % Ω 1)
        rw [(lvl_split0 L hΔ hη').2]; exact hsum
      have hpmem : ω ^ log ω (preE Ω α) ∈ PSet Ω 1 0 (argD Ω α + preE Ω α) :=
        ⟨Sub.of_summand hsum' Sub.refl, isPrincipal_add_omega0_opow _,
          hmem.2.2.1.trans (hγle.trans hlead),
          (opow_log_le_self ω hpre0).trans_lt hη'⟩
      exact (hγle.trans hlead).trans (le_starLim (m := 0) L hpreT1 hpmem)
  · refine starLim_le_of_summands (m := 0) L hξT fun e he => ?_
    rw [hξeq]
    exact summand_add_of_dvd hsp.2.1 hsp.2.2.1 hdvd he

/-- For `τ = 1` the `*`-equation of Lemma 2.37 can fail: if `η = 1` (so `ᾱ = ϑτ(Δ)`), then
`(Δ + 1)* ≥ 1`, because `1 = ϑτ(0) = τ` is itself a `ϑτ`-subterm.  With `Δ* = 0` (e.g. `Δ = Ω₁`,
`α = ε₁`, `ᾱ = ε₀`) this gives `(Δ + η)* = 1 ≠ 0 = (Γ + ρ)*`. -/
theorem lemma_2_37_star_exception (h0 : Ω 0 = 1) {Δ : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ)
    (hT : TLim Ω 1 Δ) : 1 ≤ starLim Ω 0 (Δ + 1) := by
  have h1 : (1 : Ordinal.{0}) < Ω 1 := L.one_lt 0
  have hs1 : Summand 0 (1 : Ordinal.{0}) := by
    unfold Summand; rw [zero_add, opow_one, opow_zero, mod_eq_of_lt one_lt_omega0]
  have hs : Summand 0 (Δ + 1) := by
    refine (summand_split L (m := 1)).2 ?_
    show Summand 0 ((Δ + 1) % Ω 1)
    rw [(lvl_split0 L hΔ h1).2]; exact hs1
  have hsub : Sub Ω 1 1 (Δ + 1) := Sub.of_summand hs (by rw [opow_zero]; exact Sub.refl)
  have hP : IsPrincipal (· + ·) (1 : Ordinal.{0}) := by
    rw [← opow_zero ω]; exact isPrincipal_add_omega0_opow 0
  exact le_starLim (m := 0) L (TLim.add hT (TLim.lowΩ h1)) ⟨hsub, hP, h0.le, h1⟩

/-- `(Ω₁)* = 0`: `Ω₁ = ϑ₁(0)` has no `ϑτ`-subterms.  With `lemma_2_37_star_exception`
(`Δ = Ω₁`, `τ = 1`): `(Ω₁ + 1)* = 1 ≠ 0 = (Ω₁)*`. -/
theorem starLim_Omega1 : starLim Ω 0 (Ω 1) = 0 := by
  have hd : (0 : Ordinal.{0}) < thetaLimSup Ω (1 + 1) :=
    (L.pos 2).trans (Omega_lt_thetaLimSup L 1)
  have he : thetaLim Ω 1 0 = Ω 1 := thetaLim_zero L 1
  have hT : TLim Ω 1 (Ω 1) := by
    rw [← he]; exact TLim.high le_rfl (L.pos _) (TLim.lowΩ (L.pos 1))
  rcases starLim_mem (m := 0) L hT with h | hmem
  · exact h
  · exfalso
    have hs : Sub Ω 1 (starLim Ω 0 (Ω 1)) (thetaLim Ω 1 0) := by rw [he]; exact hmem.1
    rcases Sub.app_cases L hs hd with e | ⟨-, hs'⟩
    · rw [he] at e
      exact absurd hmem.2.2.2 (by rw [e]; exact lt_irrefl _)
    · have := Sub.le_of_lt_Omega L hs' (L.pos 1)
      exact absurd ((L.pos 0).trans_le hmem.2.2.1) (not_lt.2 this)

end Bar

/-! ### Definition 2.38: τ-fine-localization -/

/-- `ᾱ^k`, the `k`-fold iterate of `·̄` (stationary at `τ̄ = τ`). -/
noncomputable def fineIter (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) (k : ℕ) : Ordinal.{0} :=
  (bar Ω)^[k] α

/-- The length `N` of the τ-fine-localization: the least `N` with `ᾱ^N = τ`. -/
noncomputable def fineLen (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : ℕ :=
  sInf {k | fineIter Ω α k = Ω 0}

/-- **Definition 2.38** (= 5.5 of [16]): the τ-fine-localization `(τ = ᾱ^N, …, ᾱ, α)`, indexed
from `τ` (`fineLoc Ω α 0 = τ`, `fineLoc Ω α N = α`). -/
noncomputable def fineLoc (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) (i : ℕ) : Ordinal.{0} :=
  fineIter Ω α (fineLen Ω α - i)

theorem fineIter_succ (α : Ordinal.{0}) (k : ℕ) :
    fineIter Ω α (k + 1) = fineIter Ω (bar Ω α) k := Function.iterate_succ_apply _ _ _

theorem fineIter_succ' (α : Ordinal.{0}) (k : ℕ) :
    fineIter Ω α (k + 1) = bar Ω (fineIter Ω α k) := Function.iterate_succ_apply' _ _ _

theorem fineLoc_top (α : Ordinal.{0}) : fineLoc Ω α (fineLen Ω α) = α := by
  unfold fineLoc; rw [Nat.sub_self]; rfl

section Fine

variable (L : Ladder Ω)
include L

theorem fineIter_isTheta0 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (k : ℕ) :
    IsTheta0 Ω (fineIter Ω α k) := by
  induction k with
  | zero => exact hα
  | succ k ih => rw [fineIter_succ']; exact bar_isTheta0 L ih

theorem exists_fineIter_eq : ∀ α : Ordinal.{0}, IsTheta0 Ω α → ∃ k, fineIter Ω α k = Ω 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH => ?_
  intro hα
  rcases hα.2.2.1.lt_or_eq with hτ | hτ
  · obtain ⟨k, hk⟩ := IH _ (bar_lt L hα hτ) (bar_isTheta0 L hα)
    exact ⟨k + 1, by rw [fineIter_succ]; exact hk⟩
  · exact ⟨0, hτ.symm⟩

theorem fineIter_fineLen {α : Ordinal.{0}} (hα : IsTheta0 Ω α) :
    fineIter Ω α (fineLen Ω α) = Ω 0 :=
  Nat.sInf_mem (exists_fineIter_eq L α hα)

theorem fineIter_of_le {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k : ℕ} (hk : fineLen Ω α ≤ k) :
    fineIter Ω α k = Ω 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact fineIter_fineLen L hα
  | succ k _ ih => rw [fineIter_succ', ih, bar_Omega0 L]

theorem Omega_lt_fineIter {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k : ℕ} (hk : k < fineLen Ω α) :
    Ω 0 < fineIter Ω α k :=
  lt_of_le_of_ne (fineIter_isTheta0 L hα k).2.2.1 fun e => Nat.notMem_of_lt_sInf hk e.symm

theorem fineIter_lt {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k : ℕ} (hk : k < fineLen Ω α) :
    fineIter Ω α (k + 1) < fineIter Ω α k := by
  rw [fineIter_succ']
  exact bar_lt L (fineIter_isTheta0 L hα k) (Omega_lt_fineIter L hα hk)

theorem fineIter_strictAnti {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {k k' : ℕ} (hkk : k < k')
    (hk' : k' ≤ fineLen Ω α) : fineIter Ω α k' < fineIter Ω α k := by
  induction k', hkk using Nat.le_induction with
  | base => exact fineIter_lt L hα (by omega)
  | succ k' hk ih => exact (fineIter_lt L hα (by omega)).trans (ih (by omega))

omit L in
theorem fineLen_Omega0 : fineLen Ω (Ω 0) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show fineIter Ω (Ω 0) 0 = Ω 0 from rfl))

/-- Definition 2.38, recursion: for `α > τ`, the fine-localization of `α` is that of `ᾱ`
followed by `α` (with `fineLen Ω τ = 0`, the case `ᾱ = τ` gives `(τ, α)`). -/
theorem fineLen_bar {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) :
    fineLen Ω α = fineLen Ω (bar Ω α) + 1 := by
  have hb := bar_isTheta0 L hα
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · show fineIter Ω α (fineLen Ω (bar Ω α) + 1) = Ω 0
    rw [fineIter_succ]; exact fineIter_fineLen L hb
  · have h0 : fineLen Ω α ≠ 0 := fun h => by
      have := fineIter_fineLen L hα; rw [h] at this; exact hτ.ne' this
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := fineIter_fineLen L hα
    rw [hm, fineIter_succ] at this
    rw [hm]; exact Nat.succ_le_succ (Nat.sInf_le this)

theorem fineLoc_bar {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (hτ : Ω 0 < α) {i : ℕ}
    (hi : i ≤ fineLen Ω (bar Ω α)) : fineLoc Ω α i = fineLoc Ω (bar Ω α) i := by
  unfold fineLoc
  rw [fineLen_bar L hα hτ,
    show fineLen Ω (bar Ω α) + 1 - i = (fineLen Ω (bar Ω α) - i) + 1 by omega, fineIter_succ]

theorem fineLoc_zero {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : fineLoc Ω α 0 = Ω 0 := by
  unfold fineLoc; rw [Nat.sub_zero]; exact fineIter_fineLen L hα

theorem fineLoc_strictMono {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i j : ℕ} (hij : i < j)
    (hj : j ≤ fineLen Ω α) : fineLoc Ω α i < fineLoc Ω α j :=
  fineIter_strictAnti L hα (by omega) (by omega)

theorem fineLoc_isTheta0 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (i : ℕ) :
    IsTheta0 Ω (fineLoc Ω α i) := fineIter_isTheta0 L hα _

/-! ### Lemma 2.39 -/

theorem lemma_2_39_iter : ∀ α : Ordinal.{0}, IsTheta0 Ω α →
    ∀ i ≤ locLen Ω α, ∃ k, fineIter Ω α k = loc Ω α i := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH => ?_
  intro hα i hi
  rcases hα.2.2.1.lt_or_eq with hτ | hτ
  · by_cases hin : i = locLen Ω α
    · exact ⟨0, by rw [hin, loc_locLen L hα]; rfl⟩
    · have hb := bar_isTheta0 L hα
      have hbα := bar_lt L hα hτ
      rcases lemma_2_37 L hα hτ with hA | ⟨-, -, hlen, hagree⟩
      · have hll := loc_loc L hα (i := locLen Ω α - 1) (by omega)
        obtain ⟨k, hk⟩ := IH _ hbα hb i (by rw [hA, hll.1]; omega)
        refine ⟨k + 1, ?_⟩
        rw [fineIter_succ, hk, hA, hll.2 i (by omega)]
      · obtain ⟨k, hk⟩ := IH _ hbα hb i (by rw [hlen]; omega)
        exact ⟨k + 1, by rw [fineIter_succ, hk, hagree i (by omega)]⟩
  · have h0 : locLen Ω α = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le (show loc Ω α 0 = α from hτ))
    have hi0 : i = 0 := by omega
    refine ⟨0, ?_⟩
    rw [hi0, loc_zero]
    exact hτ.symm

/-- **Lemma 2.39** (= 5.6 of [16]): every entry `αᵢ` of the τ-localization of `α` occurs in the
τ-fine-localization of `α`. -/
theorem lemma_2_39 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : i ≤ locLen Ω α) :
    ∃ j ≤ fineLen Ω α, fineLoc Ω α j = loc Ω α i := by
  obtain ⟨k, hk⟩ := lemma_2_39_iter L α hα i hi
  by_cases hkN : k ≤ fineLen Ω α
  · refine ⟨fineLen Ω α - k, Nat.sub_le _ _, ?_⟩
    unfold fineLoc; rw [Nat.sub_sub_self hkN]; exact hk
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [fineLoc_zero L hα, ← hk, fineIter_of_le L hα (by omega)]

/-- The gap property behind Lemma 2.40 at `β`: every `ϑτ`-term `γ ∈ (β̄, β)` has `β̄ ≤ γ̄`, so
the `·̄`-chain of `γ` passes through `β̄`. -/
def FineGapAt (Ω : ℕ → Ordinal.{0}) (β : Ordinal.{0}) : Prop :=
  ∀ γ, IsTheta0 Ω γ → bar Ω β < γ → γ < β → bar Ω β ≤ bar Ω γ

/-- Lemma 2.40, the half of the gap property that follows from §2.2 alone: if `β̄ = βₙ₋₁` (the
first alternative of Lemma 2.37), then `FineGapAt Ω β`. -/
theorem fineGapAt_of_eq_loc {β : Ordinal.{0}} (hβ : IsTheta0 Ω β) (hτ : Ω 0 < β)
    (h : bar Ω β = loc Ω β (locLen Ω β - 1)) : FineGapAt Ω β := by
  intro γ hγ h1 h2
  have hn1 := one_le_locLen L hβ hτ
  have hγτ : Ω 0 < γ := (Omega_le_bar L hβ).trans_lt h1
  have hll := loc_loc L hβ (i := locLen Ω β - 1) (by omega)
  obtain ⟨hlen, hpre⟩ := loc_prefix_between L (loc_isTheta0' L hβ _) hγ hβ
    (by rw [← h]; exact h1.le) h2.le hll.1.ge (by omega) hll.2
  have hne : locLen Ω γ ≠ locLen Ω β - 1 := fun e => by
    have := loc_locLen L hγ
    rw [e, hpre _ le_rfl, ← h] at this
    exact h1.ne this
  have hγbar : loc Ω γ (locLen Ω γ - 1) ≤ bar Ω γ := by
    rcases lemma_2_37 L hγ hγτ with e | ⟨hlt, -⟩
    · exact e.ge
    · exact hlt.le
  have hmono : loc Ω γ (locLen Ω β - 1) ≤ loc Ω γ (locLen Ω γ - 1) := by
    rcases (show locLen Ω β - 1 ≤ locLen Ω γ - 1 by omega).lt_or_eq with hl | hl
    · exact (loc_strictMono L hγ hl (by omega)).le
    · rw [hl]
  rw [h, ← hpre _ le_rfl]
  exact hmono.trans hγbar

/-- Lemma 2.39 as a subsequence statement: there is a strictly increasing index map `g` with
`fineLoc Ω α (g i) = αᵢ` for `i ≤ n`. -/
theorem lemma_2_39_subseq {α : Ordinal.{0}} (hα : IsTheta0 Ω α) :
    ∃ g : ℕ → ℕ, (∀ i ≤ locLen Ω α, g i ≤ fineLen Ω α ∧ fineLoc Ω α (g i) = loc Ω α i) ∧
      ∀ i j, i < j → j ≤ locLen Ω α → g i < g j := by
  classical
  refine ⟨fun i => if h : i ≤ locLen Ω α then Classical.choose (lemma_2_39 L hα h) else 0,
    fun i hi => ?_, fun i j hij hj => ?_⟩
  · simp only [dif_pos hi]
    exact Classical.choose_spec (lemma_2_39 L hα hi)
  · have hi : i ≤ locLen Ω α := by omega
    simp only [dif_pos hi, dif_pos hj]
    obtain ⟨hgi, hfi⟩ := Classical.choose_spec (lemma_2_39 L hα hi)
    obtain ⟨hgj, hfj⟩ := Classical.choose_spec (lemma_2_39 L hα hj)
    by_contra hcon
    have hle := not_lt.1 hcon
    have hmono : fineLoc Ω α (Classical.choose (lemma_2_39 L hα hj)) ≤
        fineLoc Ω α (Classical.choose (lemma_2_39 L hα hi)) := by
      rcases hle.lt_or_eq with h | h
      · exact (fineLoc_strictMono L hα h hgi).le
      · rw [h]
    rw [hfi, hfj] at hmono
    exact absurd (loc_strictMono L hα hij hj) (not_lt.2 hmono)

end Fine

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_add_mod0
#print axioms LogicUnity.CrossRepo.Wilken2021.dvd_add_le
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_split0
#print axioms LogicUnity.CrossRepo.Wilken2021.dom0_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.mod_lt_thetaLim0
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_one_lvl
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_zero_mod
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_zero_lvl
#print axioms LogicUnity.CrossRepo.Wilken2021.dom_add
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_add_low
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_lvl_le
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_Delta_le
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_thetaLim_add
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_add_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_add_le
#print axioms LogicUnity.CrossRepo.Wilken2021.dom0_le
#print axioms LogicUnity.CrossRepo.Wilken2021.supBelow_bdd
#print axioms LogicUnity.CrossRepo.Wilken2021.le_supBelow
#print axioms LogicUnity.CrossRepo.Wilken2021.supBelow_le_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.supBelow_eq_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_supBelow_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_30
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_30_exception
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_lastSplit
#print axioms LogicUnity.CrossRepo.Wilken2021.lastSplit_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_add_left
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_of_dvd_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_add_of_dvd
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.summand
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.lt
#print axioms LogicUnity.CrossRepo.Wilken2021.IsLastSplit.le_pre
#print axioms LogicUnity.CrossRepo.Wilken2021.bar_of_first
#print axioms LogicUnity.CrossRepo.Wilken2021.bar_of_not_first
#print axioms LogicUnity.CrossRepo.Wilken2021.isSupPt_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.BarFirst.split
#print axioms LogicUnity.CrossRepo.Wilken2021.BarFirst.end_eq_one
#print axioms LogicUnity.CrossRepo.Wilken2021.argD_add_argE
#print axioms LogicUnity.CrossRepo.Wilken2021.one_le_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.isTheta0_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_isTheta0'
#print axioms LogicUnity.CrossRepo.Wilken2021.one_le_locLen
#print axioms LogicUnity.CrossRepo.Wilken2021.locLen_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.arg0_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.bar_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.first_data
#print axioms LogicUnity.CrossRepo.Wilken2021.bar_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.bar_isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_le_bar
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_prefix_of_sub
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_prefix_between
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_36
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_36'
#print axioms LogicUnity.CrossRepo.Wilken2021.first_bounds
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_37
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_37_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_log
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_37_star
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_37_star_exception
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_Omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_succ'
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_top
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_fineIter_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_fineLen
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_of_le
#print axioms LogicUnity.CrossRepo.Wilken2021.Omega_lt_fineIter
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.fineIter_strictAnti
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLen_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLen_bar
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_bar
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.fineLoc_isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_39_iter
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_39
#print axioms LogicUnity.CrossRepo.Wilken2021.fineGapAt_of_eq_loc
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_39_subseq
