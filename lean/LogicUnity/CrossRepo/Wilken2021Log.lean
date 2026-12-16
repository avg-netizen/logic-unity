import LogicUnity.CrossRepo.Wilken2021FineLoc

/-!
# Wilken 2021, §2.2 end: Lemma 2.41 (`log`, corrected 4.10 of [55]) and Definition 2.42 (`ζ`)

Clean-room, ordinal-only.  `τ = Ω 0`, `ϑτ = thetaLim Ω 0`, `log = Ordinal.log ω`.

* `thetaLim_zero_least` — on fixed point level `0`, `ϑτ(η)` (`η < Ω₁`) is the least additive
  principal `θ ≥ τ` with `η < θ` and `ϑτ(ζ) < θ` for all `ζ < η` (from the hull definition).
* `EpsTail τ η` — `η = δ + n` with `δ ∈ E_{>τ}`, `n < ω`.  `expoT t η` is `η + 1` on such tails
  and `t + η` otherwise; `expoT_strictMono`, `expo_least` are pure ordinal arithmetic.
* `thetaLim_zero_eq_opow` — the exact value `ϑτ(η) = ω^(expoT (log τ) η)` for every `η < Ω₁`
  (this is the content of Lemma 2.4(b) at level 0, which W3 left open).
* `lemma_2_41` — **Lemma 2.41** for an arbitrary ladder (with `log τ` in place of `-1 + τ`);
  `log_Omega0_of_E1`: for `τ ∈ E₁ = {1} ∪ E`, `1 + log τ = τ`, i.e. `log τ = -1 + τ`, which is
  Wilken's exact form `lemma_2_41_E1`.
* `logend`, `zetaDeg` — **Definition 2.42**, `ζ^τ_α`, with `zetaDeg_eq` (Wilken's sup form)
  and `zetaDeg_eq_zero_iff`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-! ### Pure ordinal arithmetic -/

/-- `η = δ + n` with `δ ∈ E_{>τ}` and `n < ω` (the second case of Lemma 2.41). -/
def EpsTail (τ η : Ordinal.{0}) : Prop :=
  ∃ δ : Ordinal.{0}, ∃ n : ℕ, ω ^ δ = δ ∧ τ < δ ∧ η = δ + n

/-- The exponent of `ϑτ(η)` for `τ = ω^t` (Lemma 2.41, case `Δ = 0`). -/
noncomputable def expoT (t η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if EpsTail (ω ^ t) η then η + 1 else t + η

theorem expoT_of_tail {t η : Ordinal.{0}} (h : EpsTail (ω ^ t) η) : expoT t η = η + 1 := by
  unfold expoT; rw [if_pos h]

theorem expoT_of_not_tail {t η : Ordinal.{0}} (h : ¬ EpsTail (ω ^ t) η) : expoT t η = t + η := by
  unfold expoT; rw [if_neg h]

theorem lt_of_epsTail_base {t δ : Ordinal.{0}} (htδ : ω ^ t < δ) : t < δ :=
  (right_le_opow t one_lt_omega0).trans_lt htδ

theorem epsTail_absorb {t δ : Ordinal.{0}} (hδ : ω ^ δ = δ) (htδ : ω ^ t < δ) : t + δ = δ := by
  have h := add_omega0_opow ((lt_of_epsTail_base htδ).trans_eq hδ.symm)
  rwa [hδ] at h

theorem principal_of_eps {δ : Ordinal.{0}} (hδ : ω ^ δ = δ) : IsPrincipal (· + ·) δ := by
  rw [← hδ]; exact isPrincipal_add_omega0_opow δ

theorem add_le_expoT (t η : Ordinal.{0}) : t + η ≤ expoT t η := by
  by_cases h : EpsTail (ω ^ t) η
  · rw [expoT_of_tail h]
    obtain ⟨δ, n, hδ, htδ, rfl⟩ := h
    rw [← add_assoc, epsTail_absorb hδ htδ]
    exact le_self_add
  · rw [expoT_of_not_tail h]

theorem le_expoT (t η : Ordinal.{0}) : t ≤ expoT t η := le_self_add.trans (add_le_expoT t η)

theorem lt_opow_expoT (t η : Ordinal.{0}) : η < ω ^ expoT t η := by
  by_cases h : EpsTail (ω ^ t) η
  · rw [expoT_of_tail h]
    exact (right_le_opow η one_lt_omega0).trans_lt
      ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))
  · rw [expoT_of_not_tail h]
    by_cases hη : ω ^ η = η
    · have hle : η ≤ ω ^ t := by
        by_contra hlt
        exact h ⟨η, 0, hη, not_le.1 hlt, by rw [Nat.cast_zero, add_zero]⟩
      have hηt : η ≤ t := (opow_le_opow_iff_right one_lt_omega0).1 (by rw [hη]; exact hle)
      have hη0 : 0 < η := by
        rcases (zero_le : (0 : Ordinal.{0}) ≤ η).lt_or_eq with h0 | h0
        · exact h0
        · rw [← h0, opow_zero] at hη; exact absurd hη one_ne_zero
      exact (hηt.trans_lt (lt_add_of_pos_right t hη0)).trans_le
        (right_le_opow _ one_lt_omega0)
    · exact (lt_of_le_of_ne (right_le_opow η one_lt_omega0) (Ne.symm hη)).trans_le
        (opow_le_opow_right omega0_pos le_add_self)

/-- Past a tail base `δ`, a non-tail ordinal is at least `δ + ω`. -/
theorem add_omega0_le_of_not_tail {t δ η : Ordinal.{0}} (hδ : ω ^ δ = δ) (htδ : ω ^ t < δ)
    (hle : δ ≤ η) (hη : ¬ EpsTail (ω ^ t) η) : δ + ω ≤ η := by
  have hs := Ordinal.add_sub_cancel_of_le hle
  by_contra hlt
  push Not at hlt
  have h1 : η - δ < ω := (add_lt_add_iff_left δ).1 (by rw [hs]; exact hlt)
  obtain ⟨m, hm⟩ := lt_omega0.1 h1
  exact hη ⟨δ, m, hδ, htδ, by rw [← hm, hs]⟩

theorem natCast_add_one_lt_omega0 (n : ℕ) : (n : Ordinal.{0}) + 1 < ω :=
  isPrincipal_add_omega0 (natCast_lt_omega0 n) one_lt_omega0

theorem expoT_strictMono (t : Ordinal.{0}) {ζ η : Ordinal.{0}} (h : ζ < η) :
    expoT t ζ < expoT t η := by
  by_cases hζ : EpsTail (ω ^ t) ζ <;> by_cases hη : EpsTail (ω ^ t) η
  · rw [expoT_of_tail hζ, expoT_of_tail hη]
    exact Order.lt_add_one_iff.2 (Order.add_one_le_of_lt h)
  · rw [expoT_of_tail hζ, expoT_of_not_tail hη]
    obtain ⟨δ, n, hδ, htδ, rfl⟩ := hζ
    have hle : δ ≤ η := le_self_add.trans h.le
    have h1 := add_omega0_le_of_not_tail hδ htδ hle hη
    have h2 : t + η = η := by
      rw [← Ordinal.add_sub_cancel_of_le hle, ← add_assoc, epsTail_absorb hδ htδ]
    rw [h2, add_assoc]
    exact ((add_lt_add_iff_left δ).2 (natCast_add_one_lt_omega0 n)).trans_le h1
  · rw [expoT_of_not_tail hζ, expoT_of_tail hη]
    obtain ⟨δ, n, hδ, htδ, rfl⟩ := hη
    rcases lt_or_ge ζ δ with hζδ | hζδ
    · have : t + ζ < δ := principal_of_eps hδ (lt_of_epsTail_base htδ) hζδ
      exact this.trans_le (le_self_add.trans le_self_add)
    · exfalso
      have h1 := add_omega0_le_of_not_tail hδ htδ hζδ hζ
      have h2 : δ + n < δ + ω := (add_lt_add_iff_left δ).2 (natCast_lt_omega0 n)
      exact absurd (h.trans_le' h1) (not_lt.2 h2.le)
  · rw [expoT_of_not_tail hζ, expoT_of_not_tail hη]
    exact (add_lt_add_iff_left t).2 h

/-- `expoT t η` is the least `e ≥ t` with `η < ω^e` and `expoT t ζ < e` for all `ζ < η`. -/
theorem expoT_least (t : Ordinal.{0}) {η e : Ordinal.{0}} (hte : t ≤ e) (hη : η < ω ^ e)
    (h : ∀ ζ < η, expoT t ζ < e) : expoT t η ≤ e := by
  by_cases hT : EpsTail (ω ^ t) η
  · rw [expoT_of_tail hT]
    obtain ⟨δ, n, hδ, htδ, rfl⟩ := hT
    cases n with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hη ⊢
      have : ω ^ δ < ω ^ e := by rw [hδ]; exact hη
      exact Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 this)
    | succ m =>
      have hlt : δ + (m : Ordinal.{0}) < δ + ((m + 1 : ℕ) : Ordinal.{0}) :=
        (add_lt_add_iff_left δ).2 (by exact_mod_cast Nat.lt_succ_self m)
      have := h _ hlt
      rw [expoT_of_tail ⟨δ, m, hδ, htδ, rfl⟩] at this
      rw [Nat.cast_succ, ← add_assoc]
      exact Order.add_one_le_of_lt this
  · rw [expoT_of_not_tail hT]
    by_contra hlt
    push Not at hlt
    have hη0 : 0 < η := by
      rcases (zero_le : (0 : Ordinal.{0}) ≤ η).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, add_zero] at hlt; exact absurd hte (not_le.2 hlt)
    have hs : e - t < η := sub_lt_of_lt_add hlt hη0
    have := (add_le_expoT t (e - t)).trans_lt (h _ hs)
    rw [Ordinal.add_sub_cancel_of_le hte] at this
    exact lt_irrefl _ this

/-! ### The exact value of `ϑτ` on fixed point level `0` -/

section Exact

variable (L : Ladder Ω)
include L

theorem opow_log_Omega0 : ω ^ log ω (Ω 0) = Ω 0 := by
  obtain ⟨a, ha⟩ := Ladder.eq_opow L 0
  rw [← ha, log_opow one_lt_omega0]

/-- `ϑτ(η)` for `η < Ω₁` is the least principal `θ ≥ τ` above `η` and all `ϑτ(ζ)`, `ζ < η`
(minimality, from the hull definition). -/
theorem thetaLim_zero_least {η θ : Ordinal.{0}} (hη : η < Ω 1) (hP : IsPrincipal (· + ·) θ)
    (hτ : Ω 0 ≤ θ) (hηθ : η < θ) (hlt : ∀ ζ < η, thetaLim Ω 0 ζ < θ) :
    thetaLim Ω 0 η ≤ θ := by
  have hd : η < thetaLimSup Ω (0 + 1) := hη.trans (Omega_lt_thetaLimSup L 0)
  rcases lt_or_ge θ (Ω 1) with hθ | hθ
  swap
  · exact (thetaLim_lt (k := 0) L hd).le.trans hθ
  obtain ⟨n₀, hn⟩ := eventually_dom L hd
  obtain ⟨hn, hdn⟩ := hn n₀ le_rfl
  have hagree : ∀ ζ ≤ η, thetaLim Ω 0 ζ = theta Ω n₀ 0 ζ := fun ζ hζ =>
    thetaLim_eq_of_lt_dom L hn (hζ.trans_lt hdn)
  rw [hagree η le_rfl]
  refine theta_le_of_candidate hn ⟨hθ, ?_, Hull.lowβ hηθ⟩
  intro x hx
  induction hx with
  | lowΩ h => exact fun _ => h.trans_le hτ
  | lowβ h => exact fun _ => h
  | add _ _ ih1 ih2 =>
    exact fun hxΩ => hP (ih1 (le_self_add.trans_lt hxΩ)) (ih2 (le_add_self.trans_lt hxΩ))
  | @high k ξ hk hkn _ _ _ =>
    exact fun hxΩ => absurd hxΩ (not_lt.2
      ((L.strictMono.monotone (Nat.succ_le_of_lt hk)).trans (Omega_le_theta hkn L)))
  | self hξ _ _ =>
    exact fun _ => by rw [← hagree _ hξ.le]; exact hlt _ hξ

/-- The exact value (Lemma 2.4(b) at level 0, at the limit): `ϑτ(η) = ω^(expoT (log τ) η)`
for every `η < Ω₁`. -/
theorem thetaLim_zero_eq_opow : ∀ η : Ordinal.{0}, η < Ω 1 →
    thetaLim Ω 0 η = ω ^ expoT (log ω (Ω 0)) η := by
  intro η
  induction η using WellFoundedLT.induction with
  | _ η IH => ?_
  intro hη
  have hτ := opow_log_Omega0 L
  have hd : (0 : Ordinal.{0}) + η < thetaLimSup Ω 1 := by
    rw [zero_add]; exact hη.trans (Omega_lt_thetaLimSup L 0)
  refine le_antisymm ?_ ?_
  · refine thetaLim_zero_least L hη (isPrincipal_add_omega0_opow _) ?_ (lt_opow_expoT _ η) ?_
    · calc Ω 0 = ω ^ log ω (Ω 0) := hτ.symm
        _ ≤ _ := opow_le_opow_right omega0_pos (le_expoT _ η)
    · intro ζ hζ
      rw [IH ζ hζ (hζ.trans hη)]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 (expoT_strictMono _ hζ)
  · obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1
      (thetaLim_principal L 0 η)).resolve_left (thetaLim_pos L 0 η).ne'
    have he' : ω ^ e = thetaLim Ω 0 η := he
    rw [← he']
    refine (opow_le_opow_iff_right one_lt_omega0).2 (expoT_least _ ?_ ?_ ?_)
    · exact (opow_le_opow_iff_right one_lt_omega0).1
        (by rw [hτ, he']; exact Omega_le_thetaLim L 0 η)
    · have := lt_thetaLim_add L (dvd_zero _) hη hd
      rwa [zero_add, ← he'] at this
    · intro ζ hζ
      have := thetaLim_add_lt L (dvd_zero _) hζ hη hd
      rw [zero_add, zero_add, IH ζ hζ (hζ.trans hη), ← he'] at this
      exact (opow_lt_opow_iff_right one_lt_omega0).1 this

open Classical in
/-- **Lemma 2.41** (corrected 4.10 of [55]), for an arbitrary ladder: for `α = ϑτ(Δ + η)`,
`log(α) = α` if `Δ > 0`, `= η + 1` if `Δ = 0` and `η = δ + n` with `δ ∈ E_{>τ}`, `n < ω`, and
`= log(τ) + η` otherwise. -/
theorem lemma_2_41 {Δ η : Ordinal.{0}} (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1)
    (hd : Δ + η < thetaLimSup Ω 1) :
    log ω (thetaLim Ω 0 (Δ + η)) =
      if 0 < Δ then thetaLim Ω 0 (Δ + η)
      else if EpsTail (Ω 0) η then η + 1 else log ω (Ω 0) + η := by
  classical
  by_cases h : 0 < Δ
  · rw [if_pos h]
    have he := ((thetaLim_epsilon_iff_Delta (m := 0) L hΔ hη hd).2 h).1
    conv_lhs => rw [← he]
    exact log_opow one_lt_omega0 _
  · rw [if_neg h]
    have h0 : Δ = 0 := by
      rcases (zero_le : (0 : Ordinal.{0}) ≤ Δ).lt_or_eq with h' | h'
      · exact absurd h' h
      · exact h'.symm
    rw [h0, zero_add, thetaLim_zero_eq_opow L η hη, log_opow one_lt_omega0]
    by_cases hT : EpsTail (Ω 0) η
    · rw [if_pos hT, expoT_of_tail (by rw [opow_log_Omega0 L]; exact hT)]
    · rw [if_neg hT, expoT_of_not_tail (by rw [opow_log_Omega0 L]; exact hT)]

end Exact

/-- For `τ ∈ E₁ = {1} ∪ E`: `1 + log τ = τ`, i.e. `log τ` is Wilken's `-1 + τ`. -/
theorem log_Omega0_of_E1 {τ : Ordinal.{0}} (h : τ = 1 ∨ ω ^ τ = τ) : 1 + log ω τ = τ := by
  rcases h with rfl | h
  · rw [log_one_right, add_zero]
  · have hl : log ω τ = τ := by
      have := log_opow one_lt_omega0 τ
      rwa [h] at this
    rw [hl]
    refine one_add_of_omega0_le ?_
    have h1 : (1 : Ordinal.{0}) ≤ τ := by
      rcases (zero_le : (0 : Ordinal.{0}) ≤ τ).lt_or_eq with h0 | h0
      · exact Order.one_le_iff_pos.2 h0
      · rw [← h0, opow_zero] at h; exact absurd h one_ne_zero
    calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
      _ ≤ ω ^ τ := opow_le_opow_right omega0_pos h1
      _ = τ := h

open Classical in
/-- **Lemma 2.41** in Wilken's exact form, for `τ ∈ E₁`: the third value `log(τ) + η` is
`(-1 + τ) + η` with `1 + (-1 + τ) = τ`. -/
theorem lemma_2_41_E1 (L : Ladder Ω) (hτ : Ω 0 = 1 ∨ ω ^ Ω 0 = Ω 0) {Δ η : Ordinal.{0}}
    (hΔ : Ω 1 ∣ Δ) (hη : η < Ω 1) (hd : Δ + η < thetaLimSup Ω 1) :
    (log ω (thetaLim Ω 0 (Δ + η)) =
      if 0 < Δ then thetaLim Ω 0 (Δ + η)
      else if EpsTail (Ω 0) η then η + 1 else log ω (Ω 0) + η) ∧
    1 + log ω (Ω 0) = Ω 0 :=
  ⟨lemma_2_41 L hΔ hη hd, log_Omega0_of_E1 hτ⟩

/-! ### Definition 2.42: the degree of limit point thinning `ζ^τ_α` -/

/-- `logend(η)`: the exponent of the last summand of the Cantor normal form (`0` for `η = 0`). -/
noncomputable def logend (η : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if η = 0 then 0 else log ω (lastSplit η).2

theorem opow_logend {η : Ordinal.{0}} (hη : η ≠ 0) : ω ^ logend η = (lastSplit η).2 := by
  have hsp := lastSplit_spec hη
  obtain ⟨f, hf⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hsp.2.1).resolve_left hsp.2.2.1
  have hf' : ω ^ f = (lastSplit η).2 := hf
  unfold logend
  rw [if_neg hη, ← hf', log_opow one_lt_omega0]

/-- `logend(η) = 0` iff `η = 0` or `end(η) = 1` (i.e. `η` is `0` or a successor). -/
theorem logend_eq_zero_iff {η : Ordinal.{0}} : logend η = 0 ↔ η = 0 ∨ (lastSplit η).2 = 1 := by
  by_cases hη : η = 0
  · simp [logend, hη]
  · rw [← opow_logend hη]
    constructor
    · intro h; right; rw [h, opow_zero]
    · rintro (h | h)
      · exact absurd h hη
      · rw [← opow_zero ω] at h
        exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).1 h.le) zero_le

/-- **Definition 2.42** (= 4.11 of [55]): for `α = ϑτ(Δ + η)`,
`ζ^τ_α := logend(η)` if `η < sup_{σ<η} ϑτ(Δ+σ)`, and `0` otherwise. -/
noncomputable def zetaDeg (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if IsSupPt Ω (argD Ω α) (argE Ω α) then 0 else logend (argE Ω α)

/-- Definition 2.42 in Wilken's sup form. -/
theorem zetaDeg_eq (L : Ladder Ω) {α : Ordinal.{0}} (hα : IsTheta0 Ω α) :
    zetaDeg Ω α = if argE Ω α < supBelow Ω (argD Ω α) (argE Ω α) then logend (argE Ω α)
      else 0 := by
  classical
  have hd := (hα.spec L).1
  rw [← argD_add_argE α] at hd
  have key := lt_supBelow_iff L (Δ := argD Ω α) (η := argE Ω α) (lvl_dvd 0 _)
    (mod_lt _ (L.pos 1).ne') hd
  unfold zetaDeg
  by_cases h : IsSupPt Ω (argD Ω α) (argE Ω α)
  · rw [if_pos h, if_neg (fun h' => key.1 h' h)]
  · rw [if_neg h, if_pos (key.2 h)]

/-- `ζ^τ_α = 0` iff `η` is a sup point, `η = 0`, or `end(η) = 1` — the case split used in
Definition 3.4 (`χτ`) and Lemma 2.48(a). -/
theorem zetaDeg_eq_zero_iff {α : Ordinal.{0}} :
    zetaDeg Ω α = 0 ↔
      IsSupPt Ω (argD Ω α) (argE Ω α) ∨ argE Ω α = 0 ∨ (lastSplit (argE Ω α)).2 = 1 := by
  unfold zetaDeg
  by_cases h : IsSupPt Ω (argD Ω α) (argE Ω α)
  · rw [if_pos h]; exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · rw [if_neg h, logend_eq_zero_iff]
    constructor
    · intro h'; exact Or.inr h'
    · rintro (h' | h')
      · exact absurd h' h
      · exact h'

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.expoT_of_tail
#print axioms LogicUnity.CrossRepo.Wilken2021.expoT_of_not_tail
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_of_epsTail_base
#print axioms LogicUnity.CrossRepo.Wilken2021.epsTail_absorb
#print axioms LogicUnity.CrossRepo.Wilken2021.principal_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.add_le_expoT
#print axioms LogicUnity.CrossRepo.Wilken2021.le_expoT
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_opow_expoT
#print axioms LogicUnity.CrossRepo.Wilken2021.add_omega0_le_of_not_tail
#print axioms LogicUnity.CrossRepo.Wilken2021.natCast_add_one_lt_omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.expoT_strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.expoT_least
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_log_Omega0
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_zero_least
#print axioms LogicUnity.CrossRepo.Wilken2021.thetaLim_zero_eq_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_41
#print axioms LogicUnity.CrossRepo.Wilken2021.log_Omega0_of_E1
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_41_E1
#print axioms LogicUnity.CrossRepo.Wilken2021.opow_logend
#print axioms LogicUnity.CrossRepo.Wilken2021.logend_eq_zero_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.zetaDeg_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.zetaDeg_eq_zero_iff
