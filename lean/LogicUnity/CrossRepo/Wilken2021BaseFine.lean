import LogicUnity.CrossRepo.Wilken2021BaseLoc

/-!
# Wilken 2021, §2.3: `π_{σ,τ}` commutes with `·̄`, fine localization and `ζ` (Lemma 2.44 / 2.50.2), Lemma 2.51

Clean-room, ordinal-only continuation of `Wilken2021BaseLoc`.  Two ladders `Ω` (`τ = Ω 0`) and
`Ω'` (`σ = Ω' 0`); `BT Ω Ω'` is the base transformation `π_{σ,τ}`.

* `BT.split_comm`, `BT.argD_comm`, `BT.argE_comm` — `π` respects the split `ξ = Δ + η` (`Ω₁ ∣ Δ`,
  `η < Ω₁`) of Convention 2.28.
* `BT.lastSplit_comm` — `π` respects the normal-form split `η =NF η' + η₀`.
* `BT.isSupPt_comm` — `η = sup_{σ<η} ϑτ(Δ+σ)` transfers (via Lemma 2.30 in both systems).  Needs
  only `1 < τ` and `1 < σ`.
* `BT.barFirst_iff`, `BT.bar_comm`, `baseT_bar` — **Lemma 2.50.2**: `π(ᾱ) = (π α)‾`, and
  `BT.bar_mem`: `ᾱ ∈ Tτ[σ]`.  Needs only `1 < τ, σ`.
* `BT.fineIter_comm`, `BT.fineLen_comm`, `BT.fineLoc_comm` — fine localization commutes with `π`.
* `BT.epsTail_iff`, `BT.log_comm`, `BT.logend_comm`, `BT.expoT_comm` — `π` commutes with `log`
  on `P ∩ Ω₁` and with `logend` on `Ω₁`, for `τ, σ ∈ E`.
* `BT.zetaDeg_comm`, `baseT_zetaDeg`, `BT.zetaDeg_mem` — **Lemma 2.44**, `ζ`-part:
  `π(ζ^τ_α) = ζ^σ_{π α}` and `ζ^τ_α ∈ Tτ[σ]`, for `τ, σ ∈ E`.
* `zeta_bar_counterexample_shape` — the `σ = 1` obstruction (W5's discrepancy 3) in Lean:
  for `σ = 1` the end summand `τ` of an argument is sent to `1`.
* `arg251`, `lemma_2_51` — **Lemma 2.51**: `ω^ζ = ϑτ(1 + (-τ + ζ) -· e_ζ)` for `ζ < ω^ζ ∈ (τ, Ω₁)`;
  `lemma_2_51_comm` — `π(ω^ζ) = ω^{π ζ} = ϑσ(1 + (-σ + π ζ) -· e_{π ζ})`; `lemma_2_51_zeta`
  — `ζ^τ_{ω^ζ} = logend ζ` (`= ζ_k` for `ζ =CNF ω^{ζ₁} + ⋯ + ω^{ζ_k}`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Level-0 split facts (one ladder) -/

section OneLadder

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

theorem lvl_mod_of_lt_Omega1 {x : Ordinal.{0}} (hx : x < Ω 1) : lvl Ω 0 x = 0 ∧ x % Ω 1 = x := by
  have h := lvl_split0 L (dvd_zero (Ω 1)) hx
  rwa [zero_add] at h

private theorem lvl_mod_of_dvd {x : Ordinal.{0}} (hx : Ω 1 ∣ x) : lvl Ω 0 x = x ∧ x % Ω 1 = 0 := by
  have h := lvl_split0 L hx (L.pos 1)
  rwa [add_zero] at h

private theorem lvl_mod_add_low {a p : Ordinal.{0}} (hp : p < Ω 1) :
    lvl Ω 0 (a + p) = lvl Ω 0 a ∧ (a + p) % Ω 1 = a % Ω 1 + p := by
  have hr : a % Ω 1 + p < Ω 1 := L.principal 1 (mod_lt _ (L.pos 1).ne') hp
  have e : a + p = lvl Ω 0 a + (a % Ω 1 + p) := by rw [← add_assoc, lvl_add_mod0]
  rw [e]
  exact lvl_split0 L (lvl_dvd 0 a) hr

private theorem lvl_mod_principal {x : Ordinal.{0}} (hP : IsPrincipal (· + ·) x) (hx : Ω 1 ≤ x) :
    lvl Ω 0 x = x ∧ x % Ω 1 = 0 :=
  lvl_mod_of_dvd L (principal_dvd_of_le (L.principal 1) (L.pos 1).ne' hP
    ((L.pos 1).trans_le hx).ne' hx)

/-- The data of `α = ϑτ(Δ + η)` with `x ≤ η` in place of `η`. -/
private theorem theta0_data {α x : Ordinal.{0}} (hα : IsTheta0 Ω α) (hx : x ≤ argE Ω α)
    (hxT : TLim Ω 0 x) :
    Ω 1 ∣ argD Ω α ∧ x < Ω 1 ∧ argD Ω α + x < thetaLimSup Ω 1 ∧ TLim Ω 0 (argD Ω α + x) := by
  obtain ⟨hd, hT, -⟩ := hα.spec L
  rw [← argD_add_argE α] at hd hT
  have hΔ : Ω 1 ∣ argD Ω α := lvl_dvd 0 _
  have hη : argE Ω α < Ω 1 := mod_lt _ (L.pos 1).ne'
  exact ⟨hΔ, hx.trans_lt hη, dom0_le L hΔ hη hd hx, TLim.add (TLim_zero_lvl L hΔ hη hT) hxT⟩

omit L in
private theorem lastSplit_zero : lastSplit (0 : Ordinal.{0}) = (0, 0) := by
  unfold lastSplit
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact hp.ne_zero rfl

omit L in
private theorem lastSplit_fst_le (η : Ordinal.{0}) : (lastSplit η).1 ≤ η := by
  by_cases h : η = 0
  · rw [h, lastSplit_zero]
  · exact (lastSplit_spec h).lt.le

omit L in
theorem lastSplit_snd_le_self (η : Ordinal.{0}) : (lastSplit η).2 ≤ η := by
  by_cases h : η = 0
  · rw [h, lastSplit_zero]
  · have hs := lastSplit_spec h
    conv_rhs => rw [hs.1]
    exact le_add_self

end OneLadder

/-! ### `π` and the split `ξ = Δ + η` -/

section Base

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
include L L'

private theorem BT.split_principal {m : ℕ} {x x' : Ordinal.{0}} (hd : BT Ω Ω' m x x')
    (hP : IsPrincipal (· + ·) x) :
    (∃ i, BT Ω Ω' i (lvl Ω 0 x) (lvl Ω' 0 x')) ∧ ∃ j, BT Ω Ω' j (x % Ω 1) (x' % Ω' 1) := by
  have hf := hd.facts L L'
  have hP' := hf.2.2.2.2.2.1 hP
  by_cases hx : x < Ω 1
  · have hx' : x' < Ω' 1 := (hf.2.2.1 1).1 hx
    rw [(lvl_mod_of_lt_Omega1 L hx).1, (lvl_mod_of_lt_Omega1 L' hx').1, (lvl_mod_of_lt_Omega1 L hx).2,
      (lvl_mod_of_lt_Omega1 L' hx').2]
    exact ⟨⟨0, BT.zero L L'⟩, ⟨m, hd⟩⟩
  · have hx' : ¬ x' < Ω' 1 := fun h => hx ((hf.2.2.1 1).2 h)
    rw [(lvl_mod_principal L hP (not_lt.1 hx)).1, (lvl_mod_principal L' hP' (not_lt.1 hx')).1,
      (lvl_mod_principal L hP (not_lt.1 hx)).2, (lvl_mod_principal L' hP' (not_lt.1 hx')).2]
    exact ⟨⟨m, hd⟩, ⟨0, BT.zero L L'⟩⟩

/-- `π` respects the split `ξ = Δ + η` of Convention 2.28: `π(Δ) = Δ'` and `π(η) = η'`. -/
theorem BT.split_comm {n : ℕ} {ξ ξ' : Ordinal.{0}} (h : BT Ω Ω' n ξ ξ') :
    (∃ i, BT Ω Ω' i (lvl Ω 0 ξ) (lvl Ω' 0 ξ')) ∧ ∃ j, BT Ω Ω' j (ξ % Ω 1) (ξ' % Ω' 1) := by
  induction h with
  | @par ξ hξ hξ' =>
    have h1 : ξ < Ω 1 := hξ.trans (L.lt_succ 0)
    have h1' : ξ < Ω' 1 := hξ'.trans (L'.lt_succ 0)
    rw [(lvl_mod_of_lt_Omega1 L h1).1, (lvl_mod_of_lt_Omega1 L' h1').1, (lvl_mod_of_lt_Omega1 L h1).2,
      (lvl_mod_of_lt_Omega1 L' h1').2]
    exact ⟨⟨0, BT.zero L L'⟩, ⟨0, BT.par hξ hξ'⟩⟩
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    have hd := BT.add hτ hP hp0 hdvd ha0 ha hp hd'
    have hpf := hp.facts L L'
    by_cases hp1 : p < Ω 1
    · have hp1' : p' < Ω' 1 := (hpf.2.2.1 1).1 hp1
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := iha
      rw [(lvl_mod_add_low L hp1).1, (lvl_mod_add_low L' hp1').1, (lvl_mod_add_low L hp1).2,
        (lvl_mod_add_low L' hp1').2]
      exact ⟨⟨i, hi⟩, BT.add_dom L L' _ hj hp⟩
    · have hp1' : ¬ p' < Ω' 1 := fun h => hp1 ((hpf.2.2.1 1).2 h)
      have hP' := hpf.2.2.2.2.2.1 hP
      have hp'0 : p' ≠ 0 := fun e => hp0 (hpf.2.2.2.2.1.2 e)
      have hq : Ω 1 ∣ p :=
        principal_dvd_of_le (L.principal 1) (L.pos 1).ne' hP hp0 (not_lt.1 hp1)
      have hq' : Ω' 1 ∣ p' :=
        principal_dvd_of_le (L'.principal 1) (L'.pos 1).ne' hP' hp'0 (not_lt.1 hp1')
      have h1 : Ω 1 ∣ a + p := dvd_add' (hq.trans hdvd) hq
      have h1' : Ω' 1 ∣ a' + p' := dvd_add' (hq'.trans hd') hq'
      rw [(lvl_mod_of_dvd L h1).1, (lvl_mod_of_dvd L' h1').1, (lvl_mod_of_dvd L h1).2,
        (lvl_mod_of_dvd L' h1').2]
      exact ⟨⟨_, hd⟩, ⟨0, BT.zero L L'⟩⟩
  | @theta n₁ k ξ ξ' hξd hξ _ =>
    exact BT.split_principal L L' (BT.theta hξd hξ) (thetaLim_principal L k ξ)

/-- `π(Δ) = Δ'` for `α = ϑτ(Δ + η)`, `π α = ϑσ(Δ' + η')`. -/
theorem BT.argD_comm {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') (hα : IsTheta0 Ω α) :
    ∃ k, BT Ω Ω' k (argD Ω α) (argD Ω' α') := by
  obtain ⟨m, hm⟩ := h.arg0_comm L L' hα
  exact (hm.split_comm L L').1

/-- `π(η) = η'` for `α = ϑτ(Δ + η)`, `π α = ϑσ(Δ' + η')`. -/
theorem BT.argE_comm {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') (hα : IsTheta0 Ω α) :
    ∃ k, BT Ω Ω' k (argE Ω α) (argE Ω' α') := by
  obtain ⟨m, hm⟩ := h.arg0_comm L L' hα
  exact (hm.split_comm L L').2

/-- `π` respects the normal-form split `η =NF η' + η₀` (both components). -/
theorem BT.lastSplit_comm {n : ℕ} {η η' : Ordinal.{0}} (h : BT Ω Ω' n η η') :
    (∃ i, BT Ω Ω' i (lastSplit η).1 (lastSplit η').1) ∧
      ∃ j, BT Ω Ω' j (lastSplit η).2 (lastSplit η').2 := by
  have hf := h.facts L L'
  by_cases hη0 : η = 0
  · have hη'0 : η' = 0 := hf.2.2.2.2.1.1 hη0
    rw [hη0, hη'0, lastSplit_zero]
    exact ⟨⟨0, BT.zero L L'⟩, ⟨0, BT.zero L L'⟩⟩
  have hη'0 : η' ≠ 0 := fun e => hη0 (hf.2.2.2.2.1.2 e)
  have hs := lastSplit_spec hη0
  by_cases ha0 : (lastSplit η).1 = 0
  · have he : η = (lastSplit η).2 := by
      have := hs.1; rw [ha0, zero_add] at this; exact this
    have hP : IsPrincipal (· + ·) η := by rw [he]; exact hs.2.1
    have hs' : IsLastSplit 0 η' η' :=
      ⟨(zero_add _).symm, hf.2.2.2.2.2.1 hP, hη'0, dvd_zero _⟩
    have h2 : BT Ω Ω' n (lastSplit η).2 η' := by rw [← he]; exact h
    rw [lastSplit_eq hs', ha0]
    exact ⟨⟨0, BT.zero L L'⟩, ⟨n, h2⟩⟩
  · obtain ⟨n₁, n₂, a', p', ha, hp, e, hd'⟩ := h.inv_split L hs ha0
    have hpf := hp.facts L L'
    have hs' : IsLastSplit a' p' η' :=
      ⟨e, hpf.2.2.2.2.2.1 hs.2.1, fun e' => hs.2.2.1 (hpf.2.2.2.2.1.2 e'), hd'⟩
    rw [lastSplit_eq hs']
    exact ⟨⟨n₁, ha⟩, ⟨n₂, hp⟩⟩

omit L L' in
/-- `1` is a parameter fixed by `π` once `1 < τ` and `1 < σ`. -/
theorem BT.one (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) : BT Ω Ω' 0 1 1 := BT.par h1 h1'

/-! ### Sup points (Lemma 2.30) transfer -/

private theorem BT.supPt_fwd (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {Δ Δ' x x' : Ordinal.{0}} {i j : ℕ}
    (hΔ : BT Ω Ω' i Δ Δ') (hx : BT Ω Ω' j x x')
    (hΔd : Ω 1 ∣ Δ) (hxl : x < Ω 1) (hd : Δ + x < thetaLimSup Ω 1) (hT : TLim Ω 0 (Δ + x))
    (hΔd' : Ω' 1 ∣ Δ') (hxl' : x' < Ω' 1) (hd' : Δ' + x' < thetaLimSup Ω' 1)
    (hT' : TLim Ω' 0 (Δ' + x')) (hs : IsSupPt Ω Δ x) : IsSupPt Ω' Δ' x' := by
  have hxf := hx.facts L L'
  have h1bt := BT.one h1 h1'
  rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
  · have hx0 : x = 0 := Order.lt_one_iff.1 hx1
    rw [hxf.2.2.2.2.1.1 hx0]
    exact isSupPt_zero _
  · exfalso
    have := hs 0 (hx1 ▸ zero_lt_one)
    rw [add_zero, hx1] at this
    exact absurd ((h1.trans_le (Omega_le_thetaLim L 0 Δ)).trans_le this) (lt_irrefl _)
  · have hx1' : 1 < x' := (h1bt.lt_iff L L' hx).1 hx1
    obtain ⟨Γ, ρ, hΓ, hρ, hd2, -, he, hΔΓ, hstar⟩ := (lemma_2_30 L hΔd hxl hd hT hx1).1 hs
    rw [he] at hx
    obtain ⟨m, ξ', hξ, e'⟩ := hx.inv_theta L hd2
    obtain ⟨⟨k, hk⟩, -⟩ := hξ.split_comm L L'
    rw [(lvl_split0 L hΓ hρ).1] at hk
    have hξf := hξ.facts L L'
    refine (lemma_2_30 L' hΔd' hxl' hd' hT' hx1').2 ⟨lvl Ω' 0 ξ', ξ' % Ω' 1, lvl_dvd 0 _,
      mod_lt _ (L'.pos 1).ne', ?_, ?_, ?_, (hΔ.lt_iff L L' hk).1 hΔΓ, ?_⟩
    · rw [lvl_add_mod0]; exact hξ.dom L L' hd2
    · rw [lvl_add_mod0]; exact hξf.2.1
    · rw [lvl_add_mod0]; exact e'
    · have hΔd2 : Δ < thetaLimSup Ω (0 + 1) := le_self_add.trans_lt hd
      have hxbt : BT Ω Ω' j x x' := by rw [he]; exact hx
      rcases hΔ.star_comm L L' hΔd2 with ⟨-, h0⟩ | ⟨l, -, hl⟩
      · rw [h0]; exact zero_lt_one.trans hx1'
      · exact (hl.lt_iff L L' hxbt).1 (by rw [he] at hstar ⊢; exact hstar)

/-- Sup points transfer: `η = sup_{σ<η} ϑτ(Δ+σ)` iff `η' = sup_{σ<η'} ϑσ(Δ'+σ)`. -/
theorem BT.supPt_iff (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {Δ Δ' x x' : Ordinal.{0}} {i j : ℕ}
    (hΔ : BT Ω Ω' i Δ Δ') (hx : BT Ω Ω' j x x')
    (hΔd : Ω 1 ∣ Δ) (hxl : x < Ω 1) (hd : Δ + x < thetaLimSup Ω 1) (hT : TLim Ω 0 (Δ + x))
    (hΔd' : Ω' 1 ∣ Δ') (hxl' : x' < Ω' 1) (hd' : Δ' + x' < thetaLimSup Ω' 1)
    (hT' : TLim Ω' 0 (Δ' + x')) : IsSupPt Ω Δ x ↔ IsSupPt Ω' Δ' x' :=
  ⟨BT.supPt_fwd L L' h1 h1' hΔ hx hΔd hxl hd hT hΔd' hxl' hd' hT',
   BT.supPt_fwd L' L h1' h1 (hΔ.flip L L') (hx.flip L L') hΔd' hxl' hd' hT' hΔd hxl hd hT⟩

/-- The sup-point condition of Definitions 2.34 / 2.42 transfers along `π`, for every `x ≤ η`. -/
theorem BT.isSupPt_comm (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n j : ℕ} {α α' x x' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (hx : BT Ω Ω' j x x') (hxle : x ≤ argE Ω α) :
    IsSupPt Ω (argD Ω α) x ↔ IsSupPt Ω' (argD Ω' α') x' := by
  obtain ⟨kD, hD⟩ := hα.argD_comm L L' hαT
  obtain ⟨kE, hE⟩ := hα.argE_comm L L' hαT
  have hxle' : x' ≤ argE Ω' α' := (hx.le_iff L L' hE).1 hxle
  obtain ⟨a1, a2, a3, a4⟩ := theta0_data L hαT hxle (hx.facts L L').1
  obtain ⟨b1, b2, b3, b4⟩ := theta0_data L' (hα.isTheta0 L L' hαT) hxle' (hx.facts L L').2.1
  exact BT.supPt_iff L L' h1 h1' hD hx a1 a2 a3 a4 b1 b2 b3 b4

theorem BT.preE_comm {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    ∃ k, BT Ω Ω' k (preE Ω α) (preE Ω' α') := by
  obtain ⟨kE, hE⟩ := hα.argE_comm L L' hαT
  exact (hE.lastSplit_comm L L').1

theorem BT.endE_comm {n : ℕ} {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    ∃ k, BT Ω Ω' k (endE Ω α) (endE Ω' α') := by
  obtain ⟨kE, hE⟩ := hα.argE_comm L L' hαT
  exact (hE.lastSplit_comm L L').2

/-- `end(η) = 1 ↔ end(π η) = 1` (needs `1 < τ, σ`). -/
theorem BT.endE_eq_one_iff (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : endE Ω α = 1 ↔ endE Ω' α' = 1 := by
  obtain ⟨k, hk⟩ := hα.endE_comm L L' hαT
  exact hk.eq_iff L L' (BT.one h1 h1')

/-- The case distinction of Definition 2.34 transfers along `π` (`1 < τ, σ`). -/
theorem BT.barFirst_iff (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : BarFirst Ω α ↔ BarFirst Ω' α' := by
  obtain ⟨kE, hE⟩ := hα.argE_comm L L' hαT
  obtain ⟨kP, hP⟩ := hα.preE_comm L L' hαT
  have e0 : argE Ω α = 0 ↔ argE Ω' α' = 0 := (hE.facts L L').2.2.2.2.1
  have e1 := hα.endE_eq_one_iff L L' h1 h1' hαT
  have e2 := hα.isSupPt_comm L L' h1 h1' hαT hP (lastSplit_fst_le _)
  unfold BarFirst
  exact and_congr (not_congr e0) (or_congr e1 (not_congr e2))

/-- **Lemma 2.50.2** (and the `·̄`-claim of Lemma 2.44): `π(ᾱ) = (π α)‾`, for `1 < τ, σ`. -/
theorem BT.bar_comm (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : ∃ k, BT Ω Ω' k (bar Ω α) (bar Ω' α') := by
  by_cases h : BarFirst Ω α
  · have h' := (hα.barFirst_iff L L' h1 h1' hαT).1 h
    rw [bar_of_first h, bar_of_first h']
    obtain ⟨-, -, -, -, -, -, hd', -⟩ := first_data L hαT h
    obtain ⟨kD, hD⟩ := hα.argD_comm L L' hαT
    obtain ⟨kP, hP⟩ := hα.preE_comm L L' hαT
    obtain ⟨k, hk⟩ := BT.add_dom L L' _ hD hP
    exact ⟨_, BT.theta (k := 0) hd' hk⟩
  · have h' : ¬ BarFirst Ω' α' := fun h' => h ((hα.barFirst_iff L L' h1 h1' hαT).2 h')
    rw [bar_of_not_first h, bar_of_not_first h', hα.locLen_comm L L' hαT]
    exact hα.loc_comm L L' hαT _

theorem baseT_bar (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    baseT Ω Ω' (bar Ω α) = bar Ω' (baseT Ω Ω' α) := by
  obtain ⟨k, hk⟩ := hα.bar_comm L L' h1 h1' hαT
  rw [baseT_eq L L' hk, baseT_eq L L' hα]

/-- **Lemma 2.50.2**, membership: `ᾱ ∈ Tτ[σ]` for `α ∈ Tτ[σ]`. -/
theorem BT.bar_mem (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : TSub Ω (Ω' 0) (bar Ω α) := by
  obtain ⟨k, hk⟩ := hα.bar_comm L L' h1 h1' hαT
  exact hk.tsub L

/-! ### Fine localization commutes with `π` -/

theorem BT.fineIter_comm (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    ∀ k, ∃ m, BT Ω Ω' m (fineIter Ω α k) (fineIter Ω' α' k) := by
  intro k
  induction k with
  | zero => exact ⟨n, hα⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    rw [fineIter_succ', fineIter_succ']
    exact hm.bar_comm L L' h1 h1' (fineIter_isTheta0 L hαT k)

/-- The τ-fine-localization of `α` and the σ-fine-localization of `π α` have the same length. -/
theorem BT.fineLen_comm (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) : fineLen Ω' α' = fineLen Ω α := by
  unfold fineLen
  congr 1
  ext k
  obtain ⟨m, hm⟩ := hα.fineIter_comm L L' h1 h1' hαT k
  exact (hm.eq_iff L L' (BT.Omega0 L L')).symm

/-- **Lemma 2.44 / 2.50.2**, fine localization: `π(αᵢ) = α'ᵢ` for the fine localizations. -/
theorem BT.fineLoc_comm (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (i : ℕ) :
    ∃ m, BT Ω Ω' m (fineLoc Ω α i) (fineLoc Ω' α' i) := by
  unfold fineLoc
  rw [hα.fineLen_comm L L' h1 h1' hαT]
  exact hα.fineIter_comm L L' h1 h1' hαT _

theorem baseT_fineLoc (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (i : ℕ) :
    baseT Ω Ω' (fineLoc Ω α i) = fineLoc Ω' (baseT Ω Ω' α) i := by
  obtain ⟨k, hk⟩ := hα.fineLoc_comm L L' h1 h1' hαT i
  rw [baseT_eq L L' hk, baseT_eq L L' hα]

end Base

/-! ### Pure ordinal arithmetic for `log`, `logend` and Lemma 2.51 -/

private theorem principal_one : IsPrincipal (· + ·) (1 : Ordinal.{0}) := by
  rw [← opow_zero ω]; exact isPrincipal_add_omega0_opow 0

theorem omega0_le_of_opow_self {x : Ordinal.{0}} (h : ω ^ x = x) : ω ≤ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [opow_zero] at h; exact absurd h one_ne_zero
  · calc ω = ω ^ (1 : Ordinal.{0}) := (opow_one ω).symm
      _ ≤ ω ^ x := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hx))
      _ = x := h

theorem one_lt_of_opow_self {x : Ordinal.{0}} (h : ω ^ x = x) : 1 < x :=
  one_lt_omega0.trans_le (omega0_le_of_opow_self h)

theorem log_omega0_of_opow_self {x : Ordinal.{0}} (h : ω ^ x = x) : log ω x = x := by
  have := log_opow one_lt_omega0 x
  rwa [h] at this

/-- `b % D ≤ (a + b) % D` for additively principal `D`. -/
private theorem mod_add_ge {a b D : Ordinal.{0}} (hDP : IsPrincipal (· + ·) D) (hD0 : D ≠ 0) :
    b % D ≤ (a + b) % D := by
  rcases lt_or_ge b D with hb | hb
  · have hr : a % D + b < D := hDP (mod_lt _ hD0) hb
    have e1 : a + b = D * (a / D) + (a % D + b) := by rw [← add_assoc, div_add_mod]
    rw [e1, mul_add_mod_self, mod_eq_of_lt hr, mod_eq_of_lt hb]
    exact le_add_self
  · have hq : b / D ≠ 0 := by
      intro h0
      have := div_add_mod b D
      rw [h0, mul_zero, zero_add] at this
      exact absurd (mod_lt b hD0) (by rw [this]; exact not_lt.2 hb)
    have key : a % D + D * (b / D) = D * (b / D) := by
      obtain ⟨c, hc⟩ : ∃ c, b / D = 1 + c :=
        ⟨b / D - 1, (Ordinal.add_sub_cancel_of_le
          (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hq))).symm⟩
      rw [hc, mul_add, mul_one, ← add_assoc,
        isPrincipal_add_iff_add_left_eq_self.1 hDP _ (mod_lt _ hD0)]
    have e1 : a + b = D * (a / D + b / D) + b % D := by
      calc a + b = (D * (a / D) + a % D) + (D * (b / D) + b % D) := by
            rw [div_add_mod, div_add_mod]
        _ = D * (a / D) + (a % D + D * (b / D)) + b % D := by simp only [add_assoc]
        _ = D * (a / D + b / D) + b % D := by rw [key, mul_add]
    rw [e1, mul_add_mod_self]
    exact (mod_eq_of_lt (mod_lt b hD0)).ge

/-- The normal-form summands of `b` are summands of `a + b`. -/
theorem summand_add_right {a b e : Ordinal.{0}} (h : Summand e b) : Summand e (a + b) := by
  unfold Summand at h ⊢
  exact h.trans (mod_add_ge (isPrincipal_add_omega0_opow _) (opow_ne_zero _ omega0_ne_zero))

/-- `end(a + η) = end(η)` for `η ≠ 0`. -/
private theorem lastSplit_add_snd {a η : Ordinal.{0}} (hη : η ≠ 0) :
    (lastSplit (a + η)).2 = (lastSplit η).2 := by
  obtain ⟨η', p, hsp⟩ : ∃ η' p, IsLastSplit η' p η := ⟨_, _, lastSplit_spec hη⟩
  rw [lastSplit_eq hsp]
  have e : a + η = p * ((a + η') / p) + p := by
    rw [hsp.1, ← add_assoc]
    conv_lhs => rw [← div_add_mod (a + η') p]
    rw [add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hsp.2.1 _ (mod_lt _ hsp.2.2.1)]
  rw [lastSplit_eq (⟨e, hsp.2.1, hsp.2.2.1, dvd_mul_right _ _⟩ :
    IsLastSplit (p * ((a + η') / p)) p (a + η))]

/-- `logend(a + η) = logend(η)` for `η ≠ 0`. -/
theorem logend_add {a η : Ordinal.{0}} (hη : η ≠ 0) : logend (a + η) = logend η := by
  have h0 : a + η ≠ 0 := fun e => hη (le_antisymm (le_add_self.trans_eq e) zero_le)
  unfold logend
  rw [if_neg h0, if_neg hη, lastSplit_add_snd hη]

theorem logend_add_one (x : Ordinal.{0}) : logend (x + 1) = 0 :=
  logend_eq_zero_iff.2 (Or.inr (by
    rw [lastSplit_eq (⟨rfl, principal_one, one_ne_zero, one_dvd x⟩ : IsLastSplit x 1 (x + 1))]))

/-- `e_ζ = 1` of Lemma 2.51: `ζ = ε + n` for an epsilon number `ε` and `n < ω`. -/
def EpsPlusNat (ζ : Ordinal.{0}) : Prop :=
  ∃ ε : Ordinal.{0}, ∃ n : ℕ, ω ^ ε = ε ∧ ζ = ε + n

/-- The argument `1 + (-τ + ζ) -· e_ζ` of Lemma 2.51.  `-τ + ζ` is Mathlib's (left) `ζ - τ`, and
`-· 1` is the predecessor `Ordinal.pred` (Wilken's `-·` is truncated subtraction on the right). -/
noncomputable def arg251 (τ ζ : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if EpsPlusNat ζ then Ordinal.pred (1 + (ζ - τ)) else 1 + (ζ - τ)

/-- The arithmetic core of **Lemma 2.51**: for `τ ∈ E` and `τ < ζ < ω^ζ`, the exponent of
`ϑτ(1 + (-τ + ζ) -· e_ζ)` is `ζ`, and the argument consists of summands of `ζ`. -/
theorem expoT_arg251 {τ ζ : Ordinal.{0}} (hτ : ω ^ τ = τ) (hτζ : τ < ζ) (hζ : ζ < ω ^ ζ) :
    expoT τ (arg251 τ ζ) = ζ ∧ ∀ e, Summand e (arg251 τ ζ) → Summand e ζ := by
  have hωτ := omega0_le_of_opow_self hτ
  by_cases hE : EpsPlusNat ζ
  · obtain ⟨ε, m, hε, rfl⟩ := hE
    have hm : m ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, add_zero, hε] at hζ
      exact lt_irrefl _ hζ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hτε : τ ≤ ε := by
      by_contra hlt
      have hlt' : ε < τ := not_le.1 hlt
      have : ε + ((k.succ : ℕ) : Ordinal.{0}) < τ :=
        principal_of_eps hτ hlt' ((natCast_lt_omega0 _).trans_le hωτ)
      exact absurd hτζ (not_lt.2 this.le)
    unfold arg251
    rw [if_pos ⟨ε, k.succ, hε, rfl⟩]
    rcases hτε.lt_or_eq with hlt | rfl
    · have habs : τ + ε = ε := epsTail_absorb hε (by rw [hτ]; exact hlt)
      have h1 : (ε + ((k.succ : ℕ) : Ordinal.{0})) - τ = ε + ((k.succ : ℕ) : Ordinal.{0}) := by
        conv_lhs => rw [← habs, add_assoc]
        exact Ordinal.add_sub_cancel _ _
      have hωε := omega0_le_of_opow_self hε
      rw [h1, one_add_of_omega0_le (hωε.trans le_self_add), Nat.cast_succ, ← add_assoc,
        Ordinal.pred_add_one]
      refine ⟨?_, fun e he => summand_add_of_dvd principal_one one_ne_zero (one_dvd _) he⟩
      exact expoT_of_tail ⟨ε, k, hε, by rw [hτ]; exact hlt, rfl⟩
    · have h1 : (τ + ((k.succ : ℕ) : Ordinal.{0})) - τ = ((k.succ : ℕ) : Ordinal.{0}) :=
        Ordinal.add_sub_cancel _ _
      have h2 : (1 : Ordinal.{0}) + ((k.succ : ℕ) : Ordinal.{0}) =
          ((k.succ : ℕ) : Ordinal.{0}) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
      rw [h1, h2, Ordinal.pred_add_one]
      refine ⟨?_, fun e he => summand_add_right he⟩
      refine expoT_of_not_tail ?_
      rintro ⟨δ, n, hδ, hτδ, he⟩
      have hδle : δ ≤ ((k.succ : ℕ) : Ordinal.{0}) := le_self_add.trans_eq he.symm
      have hτδ' : τ < δ := by rw [← hτ]; exact hτδ
      exact absurd ((natCast_lt_omega0 _).trans_le (hωτ.trans hτδ'.le)) (not_lt.2 hδle)
  · unfold arg251
    rw [if_neg hE]
    have hs := Ordinal.add_sub_cancel_of_le hτζ.le
    have hinf : ω ≤ ζ - τ := by
      by_contra hlt
      obtain ⟨m, hm⟩ := lt_omega0.1 (not_le.1 hlt)
      exact hE ⟨τ, m, hτ, by rw [← hm, hs]⟩
    rw [one_add_of_omega0_le hinf]
    refine ⟨?_, fun e he => ?_⟩
    · rw [expoT_of_not_tail, hs]
      rintro ⟨δ, m, hδ, hτδ, he⟩
      apply hE
      refine ⟨δ, m, hδ, ?_⟩
      rw [← hs, he, ← add_assoc, epsTail_absorb hδ hτδ]
    · have := summand_add_right (a := τ) he
      rwa [hs] at this

/-! ### `π` commutes with `log`, `logend`, `expoT` and `ζ` (for `τ, σ ∈ E`) -/

section BaseE

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
include L L'

private theorem BT.inv_natAdd (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {δ : Ordinal.{0}} (hδ0 : δ ≠ 0) :
    ∀ (m : ℕ) {k : ℕ} {y' : Ordinal.{0}}, BT Ω Ω' k (δ + m) y' →
      ∃ j δ', BT Ω Ω' j δ δ' ∧ y' = δ' + m := by
  intro m
  induction m with
  | zero =>
    intro k y' h
    rw [Nat.cast_zero, add_zero] at h
    exact ⟨k, y', h, by rw [Nat.cast_zero, add_zero]⟩
  | succ m ih =>
    intro k y' h
    have hs : IsLastSplit (δ + m) 1 (δ + ((m + 1 : ℕ) : Ordinal.{0})) :=
      ⟨by rw [Nat.cast_succ, add_assoc], principal_one, one_ne_zero, one_dvd _⟩
    have ha0 : δ + (m : Ordinal.{0}) ≠ 0 :=
      fun e => hδ0 (le_antisymm (le_self_add.trans_eq e) zero_le)
    obtain ⟨n₁, n₂, a', p', ha, hp, e, -⟩ := h.inv_split L hs ha0
    have hp1 : 1 = p' := (BT.one h1 h1').unique L L' hp
    obtain ⟨j, δ', hδ, rfl⟩ := ih ha
    exact ⟨j, δ', hδ, by rw [e, ← hp1, Nat.cast_succ, add_assoc]⟩

private theorem BT.epsTail_fwd (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {η η' : Ordinal.{0}}
    (h : BT Ω Ω' n η η') (hη1 : η < Ω 1) (hT : EpsTail (Ω 0) η) : EpsTail (Ω' 0) η' := by
  obtain ⟨δ, m, hδ, hτδ, rfl⟩ := hT
  have hδ0 : δ ≠ 0 := ((L.pos 0).trans hτδ).ne'
  obtain ⟨j, δ', hδbt, rfl⟩ := BT.inv_natAdd L L' h1 h1' hδ0 m h
  have hδT : IsTheta0 Ω δ :=
    ⟨(hδbt.facts L L').1, principal_of_eps hδ, hτδ.le, le_self_add.trans_lt hη1⟩
  obtain ⟨hd, -, he⟩ := hδT.spec L
  obtain ⟨hd', -, he'⟩ := (hδbt.isTheta0 L L' hδT).spec L'
  obtain ⟨k, hk⟩ := hδbt.arg0_comm L L' hδT
  have hge : Ω 1 ≤ arg0 Ω δ :=
    (thetaLim_epsilon_iff (m := 0) L hd).1 (by rw [he]; exact ⟨hδ, hτδ⟩)
  have hge' : Ω' 1 ≤ arg0 Ω' δ' :=
    not_lt.1 fun h' => not_lt.2 hge (((hk.facts L L').2.2.1 1).2 h')
  have := (thetaLim_epsilon_iff (m := 0) L' hd').2 hge'
  rw [he'] at this
  exact ⟨δ', m, this.1, this.2, rfl⟩

/-- Wilken's `η = δ + n` (`δ ∈ E_{>τ}`) transfers along `π` (needs `1 < τ, σ`). -/
theorem BT.epsTail_iff (h1 : 1 < Ω 0) (h1' : 1 < Ω' 0) {n : ℕ} {η η' : Ordinal.{0}}
    (h : BT Ω Ω' n η η') (hη1 : η < Ω 1) : EpsTail (Ω 0) η ↔ EpsTail (Ω' 0) η' :=
  ⟨BT.epsTail_fwd L L' h1 h1' h hη1,
   BT.epsTail_fwd L' L h1' h1 (h.flip L L') (((h.facts L L').2.2.1 1).1 hη1)⟩

/-- `π(log p) = log(π p)` for `p ∈ P ∩ Ω₁` in the domain, `τ, σ ∈ E` (via Lemma 2.41). -/
theorem BT.log_comm (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ} {p p' : Ordinal.{0}}
    (h : BT Ω Ω' n p p') (hP : IsPrincipal (· + ·) p) (hp1 : p < Ω 1) :
    ∃ k, BT Ω Ω' k (log ω p) (log ω p') := by
  have h1 := one_lt_of_opow_self hτE
  have h1' := one_lt_of_opow_self hσE
  have hf := h.facts L L'
  by_cases hp0 : p < Ω 0
  · have e := hf.2.2.2.1 hp0
    have hp' : p < Ω' 0 := e ▸ (hf.2.2.1 0).1 hp0
    rw [e]
    exact ⟨0, BT.par ((log_le_self ω p).trans_lt hp0) ((log_le_self ω p).trans_lt hp')⟩
  have hpT : IsTheta0 Ω p := ⟨hf.1, hP, not_lt.1 hp0, hp1⟩
  have hp'T := h.isTheta0 L L' hpT
  obtain ⟨hd, -, he⟩ := hpT.spec L
  obtain ⟨hd', -, he'⟩ := hp'T.spec L'
  obtain ⟨kD, hD⟩ := h.argD_comm L L' hpT
  obtain ⟨kE, hE⟩ := h.argE_comm L L' hpT
  rw [← argD_add_argE p] at hd he
  rw [← argD_add_argE p'] at hd' he'
  have e1 := lemma_2_41 (Δ := argD Ω p) (η := argE Ω p) L (lvl_dvd 0 _)
    (mod_lt _ (L.pos 1).ne') hd
  have e2 := lemma_2_41 (Δ := argD Ω' p') (η := argE Ω' p') L' (lvl_dvd 0 _)
    (mod_lt _ (L'.pos 1).ne') hd'
  rw [he] at e1
  rw [he'] at e2
  rw [e1, e2]
  have hD0 : 0 < argD Ω p ↔ 0 < argD Ω' p' := by
    rw [pos_iff_ne_zero, pos_iff_ne_zero]; exact not_congr (hD.facts L L').2.2.2.2.1
  by_cases hΔ0 : 0 < argD Ω p
  · rw [if_pos hΔ0, if_pos (hD0.1 hΔ0)]
    exact ⟨n, h⟩
  · rw [if_neg hΔ0, if_neg (fun h' => hΔ0 (hD0.2 h'))]
    have et := hE.epsTail_iff L L' h1 h1' (mod_lt _ (L.pos 1).ne')
    by_cases ht : EpsTail (Ω 0) (argE Ω p)
    · rw [if_pos ht, if_pos (et.1 ht)]
      exact BT.add_dom L L' _ hE (BT.one h1 h1')
    · rw [if_neg ht, if_neg (fun h' => ht (et.2 h')), log_omega0_of_opow_self hτE, log_omega0_of_opow_self hσE]
      exact BT.add_dom L L' _ (BT.Omega0 L L') hE

/-- `π(logend η) = logend(π η)` for `η < Ω₁` in the domain, `τ, σ ∈ E`. -/
theorem BT.logend_comm (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ}
    {η η' : Ordinal.{0}} (h : BT Ω Ω' n η η') (hη1 : η < Ω 1) :
    ∃ k, BT Ω Ω' k (logend η) (logend η') := by
  have hf := h.facts L L'
  by_cases hη0 : η = 0
  · have hη'0 : η' = 0 := hf.2.2.2.2.1.1 hη0
    unfold logend
    rw [if_pos hη0, if_pos hη'0]
    exact ⟨0, BT.zero L L'⟩
  have hη'0 : η' ≠ 0 := fun e => hη0 (hf.2.2.2.2.1.2 e)
  unfold logend
  rw [if_neg hη0, if_neg hη'0]
  obtain ⟨-, ⟨j, hj⟩⟩ := h.lastSplit_comm L L'
  exact hj.log_comm L L' hτE hσE (lastSplit_spec hη0).2.1 ((lastSplit_snd_le_self η).trans_lt hη1)

/-- `π(expoT τ η) = expoT σ (π η)`: `π` commutes with the exponent of `ϑτ` on level `0`. -/
theorem BT.expoT_comm (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ}
    {η η' : Ordinal.{0}} (h : BT Ω Ω' n η η') (hη1 : η < Ω 1) :
    ∃ k, BT Ω Ω' k (expoT (Ω 0) η) (expoT (Ω' 0) η') := by
  have h1 := one_lt_of_opow_self hτE
  have h1' := one_lt_of_opow_self hσE
  have et := h.epsTail_iff L L' h1 h1' hη1
  by_cases ht : EpsTail (Ω 0) η
  · rw [expoT_of_tail (by rw [hτE]; exact ht), expoT_of_tail (by rw [hσE]; exact et.1 ht)]
    exact BT.add_dom L L' _ h (BT.one h1 h1')
  · rw [expoT_of_not_tail (by rw [hτE]; exact ht),
      expoT_of_not_tail (by rw [hσE]; exact fun h' => ht (et.2 h'))]
    exact BT.add_dom L L' _ (BT.Omega0 L L') h

/-- **Lemma 2.44**, `ζ`-part (= 5.6 of [55]): `π_{σ,τ}(ζ^τ_α) = ζ^σ_{π α}` for `τ, σ ∈ E`. -/
theorem BT.zetaDeg_comm (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ}
    {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    ∃ k, BT Ω Ω' k (zetaDeg Ω α) (zetaDeg Ω' α') := by
  obtain ⟨kE, hE⟩ := hα.argE_comm L L' hαT
  have e := hα.isSupPt_comm L L' (one_lt_of_opow_self hτE) (one_lt_of_opow_self hσE) hαT hE le_rfl
  unfold zetaDeg
  by_cases hs : IsSupPt Ω (argD Ω α) (argE Ω α)
  · rw [if_pos hs, if_pos (e.1 hs)]
    exact ⟨0, BT.zero L L'⟩
  · rw [if_neg hs, if_neg (fun h' => hs (e.2 h'))]
    exact hE.logend_comm L L' hτE hσE (mod_lt _ (L.pos 1).ne')

theorem baseT_zetaDeg (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ}
    {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    baseT Ω Ω' (zetaDeg Ω α) = zetaDeg Ω' (baseT Ω Ω' α) := by
  obtain ⟨k, hk⟩ := hα.zetaDeg_comm L L' hτE hσE hαT
  rw [baseT_eq L L' hk, baseT_eq L L' hα]

/-- `ζ^τ_α ∈ Tτ[σ]` for `α ∈ Tτ[σ]` (`τ, σ ∈ E`). -/
theorem BT.zetaDeg_mem (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ}
    {α α' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) :
    TSub Ω (Ω' 0) (zetaDeg Ω α) := by
  obtain ⟨k, hk⟩ := hα.zetaDeg_comm L L' hτE hσE hαT
  exact hk.tsub L

/-- The mechanism of the `σ = 1` failure (W5, discrepancy 3): for `σ = 1`, `π_{1,τ}` sends a normal
form `a + τ` (end summand `τ ≠ 1`) to `π(a) + 1` (end summand `1`).  So `end(η) = 1` does not
transfer, which switches the case of Definitions 2.34 / 2.42. -/
theorem BT.sigma_one_end (hσ : Ω' 0 = 1) (hτ1 : 1 < Ω 0) {n : ℕ} {a a' : Ordinal.{0}}
    (ha : BT Ω Ω' n a a') (hdvd : Ω 0 ∣ a) :
    (∃ k, BT Ω Ω' k (a + Ω 0) (a' + 1)) ∧ (lastSplit (a + Ω 0)).2 = Ω 0 ∧
      (lastSplit (a' + 1)).2 = 1 ∧ Ω 0 ≠ 1 := by
  have h := BT.add_dom L L' _ ha (BT.Omega0 L L')
  rw [hσ] at h
  refine ⟨h, ?_, ?_, hτ1.ne'⟩
  · rw [lastSplit_eq (⟨rfl, L.principal 0, (L.pos 0).ne', hdvd⟩ : IsLastSplit a (Ω 0) (a + Ω 0))]
  · rw [lastSplit_eq (⟨rfl, principal_one, one_ne_zero, one_dvd a'⟩ : IsLastSplit a' 1 (a' + 1))]

private theorem BT.summand_dom {n : ℕ} {x x' e : Ordinal.{0}} (h : BT Ω Ω' n x x')
    (he : Summand e x) : ∃ m y, BT Ω Ω' m (ω ^ e) y := by
  have hs := h.tsub L
  exact BT.total_summand L L' hs.1 e he fun q hq => by
    obtain ⟨r, hr, hqr, -⟩ := ParMem.of_summand L he hq
    exact hqr.trans_lt (hs.2 r hr)

end BaseE

/-! ### Lemma 2.51 -/

section L251

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

/-- **Lemma 2.51** (cf. 5.10 of [16]), first claim: for `τ ∈ E` and `ζ < α = ω^ζ ∈ (τ, Ω₁)`,
`α = ϑτ(1 + (-τ + ζ) -· e_ζ)`. -/
theorem lemma_2_51 (hτE : ω ^ Ω 0 = Ω 0) {ζ : Ordinal.{0}} (hζ : ζ < ω ^ ζ) (h1 : Ω 0 < ω ^ ζ)
    (h2 : ω ^ ζ < Ω 1) : arg251 (Ω 0) ζ < Ω 1 ∧ ω ^ ζ = thetaLim Ω 0 (arg251 (Ω 0) ζ) := by
  have hτζ : Ω 0 < ζ := by
    have : ω ^ Ω 0 < ω ^ ζ := by rw [hτE]; exact h1
    exact (opow_lt_opow_iff_right one_lt_omega0).1 this
  obtain ⟨he, -⟩ := expoT_arg251 hτE hτζ hζ
  have hlt : arg251 (Ω 0) ζ < Ω 1 := by
    have := lt_opow_expoT (Ω 0) (arg251 (Ω 0) ζ)
    rw [he] at this
    exact this.trans h2
  refine ⟨hlt, ?_⟩
  rw [thetaLim_zero_eq_opow L _ hlt, log_omega0_of_opow_self hτE, he]

/-- An epsilon number `δ ∈ (τ, Ω₁)` is a sup point over level `0`. -/
theorem isSupPt_zero_of_eps (hτE : ω ^ Ω 0 = Ω 0) {δ : Ordinal.{0}} (hδ : ω ^ δ = δ)
    (hτδ : Ω 0 < δ) (hδ1 : δ < Ω 1) : IsSupPt Ω 0 δ := by
  intro σ hσ
  rw [zero_add, thetaLim_zero_eq_opow L σ (hσ.trans hδ1), log_omega0_of_opow_self hτE]
  conv_rhs => rw [← hδ]
  refine opow_le_opow_right omega0_pos (le_of_lt ?_)
  have hδP := principal_of_eps hδ
  by_cases ht : EpsTail (ω ^ Ω 0) σ
  · rw [expoT_of_tail ht]; exact hδP hσ (one_lt_of_opow_self hδ)
  · rw [expoT_of_not_tail ht]; exact hδP hτδ hσ

/-- For `τ ∈ E`, a nonzero `η ∈ Tτ ∩ Ω₁` that is not of the form `δ + n` (`δ ∈ E_{>τ}`, `n < ω`)
is not a sup point over level `0` (via Lemma 2.30 and Lemma 2.29). -/
theorem not_isSupPt_zero_of_not_epsTail (hτE : ω ^ Ω 0 = Ω 0) {η : Ordinal.{0}} (hη1 : η < Ω 1)
    (hT : TLim Ω 0 η) (hη0 : η ≠ 0) (ht : ¬ EpsTail (Ω 0) η) : ¬ IsSupPt Ω 0 η := by
  intro hs
  have hd : η < thetaLimSup Ω 1 := hη1.trans (Omega_lt_thetaLimSup L 0)
  rcases lt_trichotomy η 1 with h0 | h0 | h0
  · exact hη0 (Order.lt_one_iff.1 h0)
  · have := hs 0 (h0 ▸ zero_lt_one)
    rw [add_zero, thetaLim_zero L, h0] at this
    exact absurd this (not_le.2 (one_lt_of_opow_self hτE))
  · obtain ⟨Γ, ρ, hΓ, hρ, hd2, -, hηe, hΓ0, -⟩ :=
      (lemma_2_30 L (dvd_zero _) hη1 (by rw [zero_add]; exact hd) (by rw [zero_add]; exact hT)
        h0).1 hs
    have := (thetaLim_epsilon_iff_Delta (m := 0) L hΓ hρ hd2).2 hΓ0
    rw [← hηe] at this
    exact ht ⟨η, 0, this.1, this.2, by rw [Nat.cast_zero, add_zero]⟩

/-- **Lemma 2.51**, last claim, in general form: for `τ ∈ E` and `ζ < α = ω^ζ ∈ (τ, τ^∞)`,
`ζ^τ_α = logend(ζ)`. -/
theorem lemma_2_51_zeta (hτE : ω ^ Ω 0 = Ω 0) {ζ : Ordinal.{0}} (hζ : ζ < ω ^ ζ)
    (h1 : Ω 0 < ω ^ ζ) (h2 : ω ^ ζ < oneInf Ω) : zetaDeg Ω (ω ^ ζ) = logend ζ := by
  have h2' : ω ^ ζ < Ω 1 := h2.trans (oneInf_lt L)
  have hτζ : Ω 0 < ζ := by
    have : ω ^ Ω 0 < ω ^ ζ := by rw [hτE]; exact h1
    exact (opow_lt_opow_iff_right one_lt_omega0).1 this
  obtain ⟨he, -⟩ := expoT_arg251 hτE hτζ hζ
  obtain ⟨hlt, hα⟩ := lemma_2_51 L hτE hζ h1 h2'
  obtain ⟨η, hη⟩ : ∃ η, η = arg251 (Ω 0) ζ := ⟨_, rfl⟩
  rw [← hη] at he hlt hα
  have hd : η < thetaLimSup Ω 1 := hlt.trans (Omega_lt_thetaLimSup L 0)
  have harg : arg0 Ω (ω ^ ζ) = η := by rw [hα]; exact arg0_thetaLim L hd
  have hD : argD Ω (ω ^ ζ) = 0 := by unfold argD; rw [harg]; exact (lvl_mod_of_lt_Omega1 L hlt).1
  have hE : argE Ω (ω ^ ζ) = η := by unfold argE; rw [harg]; exact (lvl_mod_of_lt_Omega1 L hlt).2
  unfold zetaDeg
  rw [hD, hE]
  by_cases ht : EpsTail (Ω 0) η
  · rw [expoT_of_tail (by rw [hτE]; exact ht)] at he
    rw [← he, logend_add_one]
    obtain ⟨δ, m, hδ, hτδ, hηe⟩ := ht
    cases m with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hηe
      rw [if_pos (by rw [hηe]; exact isSupPt_zero_of_eps L hτE hδ hτδ (hηe ▸ hlt))]
    | succ m =>
      have hl : logend η = 0 := by rw [hηe, Nat.cast_succ, ← add_assoc, logend_add_one]
      by_cases hs : IsSupPt Ω 0 η
      · rw [if_pos hs]
      · rw [if_neg hs, hl]
  · rw [expoT_of_not_tail (by rw [hτE]; exact ht)] at he
    have hη0 : η ≠ 0 := by
      rintro rfl
      rw [add_zero] at he
      exact absurd he hτζ.ne
    have hηα : η < ω ^ ζ := by
      have := lt_thetaLim_add L (dvd_zero (Ω 1)) hlt (by rw [zero_add]; exact hd)
      rwa [zero_add, ← hα] at this
    have hT : TLim Ω 0 η := (TLim_zero_iff_lt_oneInf L hlt).2 (hηα.trans h2)
    rw [if_neg (not_isSupPt_zero_of_not_epsTail L hτE hlt hT hη0 ht), ← he, logend_add hη0]

/-- **Lemma 2.51**, last claim, Wilken's form: for `ζ =NF ζ' + ω^{ζ_k}`, `ζ^τ_{ω^ζ} = ζ_k`. -/
theorem lemma_2_51_zeta' (hτE : ω ^ Ω 0 = Ω 0) {ζ ζ' ζk : Ordinal.{0}} (hζ : ζ < ω ^ ζ)
    (h1 : Ω 0 < ω ^ ζ) (h2 : ω ^ ζ < oneInf Ω) (hs : IsLastSplit ζ' (ω ^ ζk) ζ) :
    zetaDeg Ω (ω ^ ζ) = ζk := by
  rw [lemma_2_51_zeta L hτE hζ h1 h2]
  unfold logend
  rw [if_neg hs.ne_zero, lastSplit_eq hs]
  exact log_opow one_lt_omega0 ζk

/-! #### The `·̄`-claim of Lemma 2.51 -/

omit L in
private theorem dvd_add_of_dvd_right {p x a : Ordinal.{0}} (hP : IsPrincipal (· + ·) p)
    (hp0 : p ≠ 0) (hpa : p ∣ a) (ha0 : a ≠ 0) : p ∣ x + a := by
  obtain ⟨c, rfl⟩ := hpa
  have hc : c ≠ 0 := by rintro rfl; exact ha0 (mul_zero p)
  obtain ⟨c', hc'⟩ : ∃ c', c = 1 + c' :=
    ⟨c - 1, (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hc))).symm⟩
  have key : x % p + p * c = p * c := by
    rw [hc', mul_add, mul_one, ← add_assoc,
      isPrincipal_add_iff_add_left_eq_self.1 hP _ (mod_lt _ hp0)]
  refine ⟨x / p + c, ?_⟩
  calc x + p * c = p * (x / p) + (x % p + p * c) := by rw [← add_assoc, div_add_mod]
    _ = p * (x / p + c) := by rw [key, mul_add]

/-- A principal `γ ∈ [τ, Ω₁)` that is a `Sub₀`-subterm of a principal `x ∈ Tτ ∩ Ω₁` is `≤ x`. -/
private theorem sub_le_of_principal {x γ : Ordinal.{0}} (hxT : TLim Ω 0 x)
    (hxP : IsPrincipal (· + ·) x) (hx1 : x < Ω 1) (hs : Sub Ω 0 γ x)
    (hγP : IsPrincipal (· + ·) γ) (hγ0 : Ω 0 ≤ γ) (hγ1 : γ < Ω 1) : γ ≤ x := by
  by_cases hx0 : x < Ω 0
  · exact Sub.le_of_lt_Omega L hs hx0
  · exact PSet_le_self L ⟨hxT, hxP, not_lt.1 hx0, hx1⟩ ⟨hs, hγP, hγ0, hγ1⟩

private theorem argD_ne_zero_of_eps {δ : Ordinal.{0}} (hδT : IsTheta0 Ω δ) (hδ : ω ^ δ = δ)
    (hτδ : Ω 0 < δ) : argD Ω δ ≠ 0 := by
  obtain ⟨hd, -, he⟩ := hδT.spec L
  have hge : Ω 1 ≤ arg0 Ω δ :=
    (thetaLim_epsilon_iff (m := 0) L hd).1 (by rw [he]; exact ⟨hδ, hτδ⟩)
  intro h0
  have := argD_add_argE (Ω := Ω) δ
  rw [h0, zero_add] at this
  exact absurd (this ▸ (mod_lt (arg0 Ω δ) (L.pos 1).ne' : argE Ω δ < Ω 1)) (not_lt.2 hge)

/-- For `α = ϑτ(η)` (level `0`): if `δ` is `τ` or of positive level, lies below `α`, and bounds
every proper element of `Pτ(α)`, then `αₙ₋₁ = δ` (via Lemma 2.33(a)). -/
private theorem loc_pred_eq {α δ : Ordinal.{0}} (hαT : IsTheta0 Ω α) (hτα : Ω 0 < α)
    (hD : argD Ω α = 0) (hδT : IsTheta0 Ω δ) (hδα : δ < α) (hδl : δ = Ω 0 ∨ argD Ω δ ≠ 0)
    (hmax : ∀ γ ∈ PSet Ω 0 0 α, γ < α → γ ≤ δ) : loc Ω α (locLen Ω α - 1) = δ := by
  have hn := one_le_locLen L hαT hτα
  have hβT := loc_isTheta0' L hαT (locLen Ω α - 1)
  have hβα : loc Ω α (locLen Ω α - 1) < α := loc_lt_of_lt_locLen L hαT (by omega)
  have hle : loc Ω α (locLen Ω α - 1) ≤ δ := by
    rcases Nat.eq_zero_or_pos (locLen Ω α - 1) with h0 | hpos
    · rw [h0, loc_zero]; exact hδT.2.2.1
    · exact hmax _ (loc_mem_PSet L hαT hpos) hβα
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  rcases hδl with rfl | hδD
  · exact absurd hβT.2.2.1 (not_le.2 hlt)
  · obtain ⟨hd, -, he⟩ := hδT.spec L
    have h1 : loc Ω α (locLen Ω α - 1) < thetaLim Ω 0 (arg0 Ω δ) := by rw [he]; exact hlt
    have h2 : thetaLim Ω 0 (arg0 Ω δ) < loc Ω α (locLen Ω α - 1 + 1) := by
      rw [he, Nat.sub_add_cancel hn, loc_locLen L hαT]; exact hδα
    have := loc_gap_lvl L hαT (by omega) hd h1 h2
    rw [Nat.sub_add_cancel hn, loc_locLen L hαT] at this
    exact hδD (le_antisymm (this.trans_eq hD) zero_le)

/-- **Lemma 2.51**, `·̄`-claim: for `τ ∈ E`, `ζ < α = ω^ζ ∈ (τ, τ^∞)` and `ζ =NF ζ' + ω^{ζ_k}` with
`ζ' ≠ 0` (i.e. `k > 1`, `α ∈ P \ M`), `ᾱ = ω^{ζ'}`: `·̄` cancels the last factor. -/
theorem lemma_2_51_bar (hτE : ω ^ Ω 0 = Ω 0) {ζ ζ' ζk : Ordinal.{0}} (hζ : ζ < ω ^ ζ)
    (h1 : Ω 0 < ω ^ ζ) (h2 : ω ^ ζ < oneInf Ω) (hs : IsLastSplit ζ' (ω ^ ζk) ζ)
    (hζ'0 : ζ' ≠ 0) : bar Ω (ω ^ ζ) = ω ^ ζ' := by
  have h2' : ω ^ ζ < Ω 1 := h2.trans (oneInf_lt L)
  have hτζ : Ω 0 < ζ := by
    have : ω ^ Ω 0 < ω ^ ζ := by rw [hτE]; exact h1
    exact (opow_lt_opow_iff_right one_lt_omega0).1 this
  obtain ⟨he, -⟩ := expoT_arg251 hτE hτζ hζ
  obtain ⟨hlt, hα⟩ := lemma_2_51 L hτE hζ h1 h2'
  obtain ⟨η, hη⟩ : ∃ η, η = arg251 (Ω 0) ζ := ⟨_, rfl⟩
  rw [← hη] at he hlt hα
  have hd : η < thetaLimSup Ω 1 := hlt.trans (Omega_lt_thetaLimSup L 0)
  have harg : arg0 Ω (ω ^ ζ) = η := by rw [hα]; exact arg0_thetaLim L hd
  have hD : argD Ω (ω ^ ζ) = 0 := by
    unfold argD; rw [harg]; exact (lvl_mod_of_lt_Omega1 L hlt).1
  have hE : argE Ω (ω ^ ζ) = η := by
    unfold argE; rw [harg]; exact (lvl_mod_of_lt_Omega1 L hlt).2
  have hαT : IsTheta0 Ω (ω ^ ζ) := isTheta0_of_lt_oneInf L (isPrincipal_add_omega0_opow ζ) h1.le h2
  have hηα : η < ω ^ ζ := by
    have := lt_thetaLim_add L (dvd_zero (Ω 1)) hlt (by rw [zero_add]; exact hd)
    rwa [zero_add, ← hα] at this
  have hηT : TLim Ω 0 η := (TLim_zero_iff_lt_oneInf L hlt).2 (hηα.trans h2)
  have hη0 : η ≠ 0 := by
    rintro rfl
    rw [thetaLim_zero L] at hα
    exact absurd hα h1.ne'
  have hpre : preE Ω (ω ^ ζ) = (lastSplit η).1 := by unfold preE; rw [hE]
  have hend : endE Ω (ω ^ ζ) = (lastSplit η).2 := by unfold endE; rw [hE]
  have hbarF : BarFirst Ω (ω ^ ζ) → bar Ω (ω ^ ζ) = ω ^ expoT (Ω 0) (lastSplit η).1 := by
    intro hF
    rw [bar_of_first hF, hD, zero_add, hpre,
      thetaLim_zero_eq_opow L _ ((lastSplit_fst_le η).trans_lt hlt), log_omega0_of_opow_self hτE]
  have hnotF : ∀ a p, IsLastSplit a p η → p ≠ 1 → IsSupPt Ω 0 a → ¬ BarFirst Ω (ω ^ ζ) := by
    intro a p hsp hp1 hsa hF
    have e1 : preE Ω (ω ^ ζ) = a := by rw [hpre, lastSplit_eq hsp]
    have e2 : endE Ω (ω ^ ζ) = p := by rw [hend, lastSplit_eq hsp]
    rcases hF.2 with h | h
    · exact hp1 (e2.symm.trans h)
    · exact h (by rw [hD, e1]; exact hsa)
  have hbarN : ∀ δ, ¬ BarFirst Ω (ω ^ ζ) → IsTheta0 Ω δ → δ < ω ^ ζ →
      (δ = Ω 0 ∨ argD Ω δ ≠ 0) → (∀ γ ∈ PSet Ω 0 0 (ω ^ ζ), γ < ω ^ ζ → γ ≤ δ) →
      bar Ω (ω ^ ζ) = δ := fun δ hF hδT hδα hδl hmax => by
    rw [bar_of_not_first hF]; exact loc_pred_eq L hαT h1 hD hδT hδα hδl hmax
  have hsubη : ∀ γ ∈ PSet Ω 0 0 (ω ^ ζ), γ < ω ^ ζ → Sub Ω 0 γ η := by
    intro γ hγ hlt'
    have hγ1 : Sub Ω 0 γ (thetaLim Ω 0 η) := hα ▸ hγ.1
    rcases Sub.app_cases L hγ1 hd with e | ⟨-, hs'⟩
    · exact absurd (e.trans hα.symm) hlt'.ne
    · exact hs'
  by_cases ht : EpsTail (Ω 0) η
  · rw [expoT_of_tail (by rw [hτE]; exact ht)] at he
    have hs1 : IsLastSplit η 1 ζ := ⟨he.symm, principal_one, one_ne_zero, one_dvd η⟩
    have hζ' : ζ' = η := (hs.unique hs1).1
    rw [hζ']
    obtain ⟨δ, m, hδ, hτδ, hηe⟩ := ht
    cases m with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hηe
      have hsp : IsLastSplit 0 δ η :=
        ⟨by rw [hηe, zero_add], principal_of_eps hδ, ((L.pos 0).trans hτδ).ne', dvd_zero δ⟩
      have hF := hnotF 0 δ hsp (one_lt_of_opow_self hδ).ne' (isSupPt_zero _)
      have hδT : IsTheta0 Ω δ := ⟨hηe ▸ hηT, principal_of_eps hδ, hτδ.le, hηe ▸ hlt⟩
      have hb := hbarN δ hF hδT (hηe ▸ hηα) (Or.inr (argD_ne_zero_of_eps L hδT hδ hτδ))
        fun γ hγ hlt' => sub_le_of_principal L hδT.1 hδT.2.1 hδT.2.2.2
          (hηe ▸ hsubη γ hγ hlt') hγ.2.1 hγ.2.2.1 hγ.2.2.2
      rw [hb, hηe, hδ]
    | succ m =>
      have hsp : IsLastSplit (δ + m) 1 η :=
        ⟨by rw [hηe, Nat.cast_succ, add_assoc], principal_one, one_ne_zero, one_dvd _⟩
      have hF : BarFirst Ω (ω ^ ζ) :=
        ⟨by rw [hE]; exact hη0, Or.inl (by rw [hend, lastSplit_eq hsp])⟩
      rw [hbarF hF, lastSplit_eq hsp]
      show ω ^ expoT (Ω 0) (δ + m) = ω ^ η
      rw [expoT_of_tail (by rw [hτE]; exact ⟨δ, m, hδ, hτδ, rfl⟩), hηe, Nat.cast_succ, add_assoc]
  · rw [expoT_of_not_tail (by rw [hτE]; exact ht)] at he
    obtain ⟨a, p, hsp⟩ : ∃ a p, IsLastSplit a p η := ⟨_, _, lastSplit_spec hη0⟩
    have hpP := hsp.2.1
    have hp0 := hsp.2.2.1
    have hpη : p ≤ η := by rw [hsp.1]; exact le_add_self
    have hpT : TLim Ω 0 p := TLim_of_summands_subset L hηT fun e he' => by
      rw [hsp.1]; exact summand_lift_end hpP hp0 he'
    by_cases hp1 : p = 1
    · have hF : BarFirst Ω (ω ^ ζ) :=
        ⟨by rw [hE]; exact hη0, Or.inl (by rw [hend, lastSplit_eq hsp]; exact hp1)⟩
      rw [hbarF hF, lastSplit_eq hsp]
      show ω ^ expoT (Ω 0) a = ω ^ ζ'
      have hs' : IsLastSplit (Ω 0 + a) 1 ζ :=
        ⟨by rw [← he, hsp.1, hp1, add_assoc], principal_one, one_ne_zero, one_dvd _⟩
      rw [(hs.unique hs').1, expoT_of_not_tail]
      rw [hτE]
      rintro ⟨δ, m, hδ, hτδ, hae⟩
      exact ht ⟨δ, m + 1, hδ, hτδ, by rw [hsp.1, hae, hp1, Nat.cast_succ, add_assoc]⟩
    · by_cases ha0 : a = 0
      · have hηp : η = p := by rw [hsp.1, ha0, zero_add]
        have hpτ : p ≤ Ω 0 := by
          by_contra hgt
          have habs : Ω 0 + p = p := isPrincipal_add_iff_add_left_eq_self.1 hpP _ (not_le.1 hgt)
          have hs0 : IsLastSplit 0 p ζ := ⟨by rw [← he, hηp, habs, zero_add], hpP, hp0, dvd_zero p⟩
          exact hζ'0 (hs.unique hs0).1
        have hs' : IsLastSplit (Ω 0) p ζ := ⟨by rw [← he, hηp], hpP, hp0,
          principal_dvd_of_le hpP hp0 (L.principal 0) (L.pos 0).ne' hpτ⟩
        have hF := hnotF 0 p (ha0 ▸ hsp) hp1 (isSupPt_zero _)
        have hb := hbarN (Ω 0) hF (isTheta0_Omega0 L) h1 (Or.inl rfl) fun γ hγ hlt' =>
          (sub_le_of_principal L hpT hpP (hpη.trans_lt hlt) (hηp ▸ hsubη γ hγ hlt') hγ.2.1
            hγ.2.2.1 hγ.2.2.2).trans hpτ
        rw [hb, (hs.unique hs').1, hτE]
      · have hs' : IsLastSplit (Ω 0 + a) p ζ :=
          ⟨by rw [← he, hsp.1, add_assoc], hpP, hp0,
            dvd_add_of_dvd_right hpP hp0 hsp.2.2.2 ha0⟩
        have hζ' : ζ' = Ω 0 + a := (hs.unique hs').1
        have haT : TLim Ω 0 a := TLim_of_summands_subset L hηT fun e he' => hsp.summand he'
        have ha1 : a < Ω 1 := hsp.lt.trans hlt
        have hpa : p ≤ a := le_of_dvd ha0 hsp.2.2.2
        obtain ⟨c, hc⟩ := principal_eq_opow hpP hp0
        have hc0 : c ≠ 0 := by rintro rfl; rw [opow_zero] at hc; exact hp1 hc.symm
        have hω : ω ≤ p := hc ▸ left_le_opow ω (pos_iff_ne_zero.2 hc0)
        by_cases hsa : IsSupPt Ω 0 a
        · have ha1' : 1 < a := one_lt_omega0.trans_le (hω.trans hpa)
          obtain ⟨Γ, ρ, hΓ, hρ, hd2, -, hae, hΓ0, -⟩ := (lemma_2_30 L (dvd_zero _) ha1
            (by rw [zero_add]; exact ha1.trans (Omega_lt_thetaLimSup L 0))
            (by rw [zero_add]; exact haT) ha1').1 hsa
          have heps := (thetaLim_epsilon_iff_Delta (m := 0) L hΓ hρ hd2).2 hΓ0
          rw [← hae] at heps
          have haTh : IsTheta0 Ω a := ⟨haT, principal_of_eps heps.1, heps.2.le, ha1⟩
          have hF := hnotF a p hsp hp1 hsa
          have hb := hbarN a hF haTh (hsp.lt.trans hηα)
            (Or.inr (argD_ne_zero_of_eps L haTh heps.1 heps.2)) fun γ hγ hlt' => by
              rcases Sub.add_cases L (hsp.1 ▸ hsubη γ hγ hlt') with e | hs'' | hs''
              · exact absurd (e ▸ hγ.2.1) (not_principal_add ha0 hp0 hpa)
              · exact PSet_le_self L haTh ⟨hs'', hγ.2.1, hγ.2.2.1, hγ.2.2.2⟩
              · exact (sub_le_of_principal L hpT hpP (hpη.trans_lt hlt) hs'' hγ.2.1 hγ.2.2.1
                  hγ.2.2.2).trans hpa
          rw [hb, hζ', epsTail_absorb heps.1 (by rw [hτE]; exact heps.2), heps.1]
        · have hF : BarFirst Ω (ω ^ ζ) :=
            ⟨by rw [hE]; exact hη0, Or.inr (by rw [hD, hpre, lastSplit_eq hsp]; exact hsa)⟩
          rw [hbarF hF, lastSplit_eq hsp]
          show ω ^ expoT (Ω 0) a = ω ^ ζ'
          rw [hζ', expoT_of_not_tail]
          rw [hτE]
          rintro ⟨δ, m, hδ, hτδ, hae⟩
          cases m with
          | zero =>
            rw [Nat.cast_zero, add_zero] at hae
            exact hsa (hae ▸ isSupPt_zero_of_eps L hτE hδ hτδ (hae ▸ ha1))
          | succ m =>
            have hωP : IsPrincipal (· + ·) (ω : Ordinal.{0}) := by
              rw [← opow_one ω]; exact isPrincipal_add_omega0_opow 1
            have hωa : ω ∣ a :=
              (principal_dvd_of_le hωP omega0_ne_zero hpP hp0 hω).trans hsp.2.2.2
            have hlim : Order.IsSuccPrelimit a := Ordinal.isSuccPrelimit_iff_omega0_dvd.2 hωa
            rw [hae, Nat.cast_succ, ← add_assoc] at hlim
            exact Order.not_isSuccPrelimit_add_one _ hlim

end L251

/-- **Lemma 2.51**, commutation: for `τ, σ ∈ E`, `ζ ∈ Tτ[σ]` with `ζ < ω^ζ ∈ (τ, Ω₁)`:
`π_{σ,τ}(ω^ζ) = ω^{π(ζ)} = ϑσ(1 + (-σ + π ζ) -· e_{π ζ})`. -/
theorem lemma_2_51_comm {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
    (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ} {ζ ζ' : Ordinal.{0}}
    (hζbt : BT Ω Ω' n ζ ζ') (hζ : ζ < ω ^ ζ) (h1 : Ω 0 < ω ^ ζ) (h2 : ω ^ ζ < Ω 1) :
    (∃ k, BT Ω Ω' k (ω ^ ζ) (ω ^ ζ')) ∧ ζ' < ω ^ ζ' ∧ Ω' 0 < ω ^ ζ' ∧ ω ^ ζ' < Ω' 1 ∧
      ω ^ ζ' = thetaLim Ω' 0 (arg251 (Ω' 0) ζ') := by
  have hτζ : Ω 0 < ζ := by
    have : ω ^ Ω 0 < ω ^ ζ := by rw [hτE]; exact h1
    exact (opow_lt_opow_iff_right one_lt_omega0).1 this
  obtain ⟨he, hS⟩ := expoT_arg251 hτE hτζ hζ
  obtain ⟨hlt, hα⟩ := lemma_2_51 L hτE hζ h1 h2
  obtain ⟨η, hη⟩ : ∃ η, η = arg251 (Ω 0) ζ := ⟨_, rfl⟩
  rw [← hη] at he hS hlt hα
  obtain ⟨m, η', hηbt⟩ := BT.recon L L' η fun e he' => BT.summand_dom L L' hζbt (hS e he')
  obtain ⟨k, hk⟩ := hηbt.expoT_comm L L' hτE hσE hlt
  rw [he] at hk
  have hz : ζ' = expoT (Ω' 0) η' := hζbt.unique L L' hk
  have hd : η < thetaLimSup Ω (0 + 1) := hlt.trans (Omega_lt_thetaLimSup L 0)
  have hθ := BT.theta (k := 0) hd hηbt
  have hη'1 : η' < Ω' 1 := ((hηbt.facts L L').2.2.1 1).1 hlt
  have hθ' : thetaLim Ω' 0 η' = ω ^ ζ' := by
    rw [thetaLim_zero_eq_opow L' _ hη'1, log_omega0_of_opow_self hσE, hz]
  rw [← hα, hθ'] at hθ
  have a1 : ζ' < ω ^ ζ' := (hζbt.lt_iff L L' hθ).1 hζ
  have a2 : Ω' 0 < ω ^ ζ' := ((BT.Omega0 L L').lt_iff L L' hθ).1 h1
  have a3 : ω ^ ζ' < Ω' 1 := ((hθ.facts L L').2.2.1 1).1 h2
  exact ⟨⟨_, hθ⟩, a1, a2, a3, (lemma_2_51 L' hσE a1 a2 a3).2⟩

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_mod_of_lt_Omega1
#print axioms LogicUnity.CrossRepo.Wilken2021.lastSplit_snd_le_self
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.split_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.argD_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.argE_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.lastSplit_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.one
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.supPt_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.isSupPt_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.preE_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.endE_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.endE_eq_one_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.barFirst_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.bar_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_bar
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.bar_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.fineIter_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.fineLen_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.fineLoc_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_fineLoc
#print axioms LogicUnity.CrossRepo.Wilken2021.omega0_le_of_opow_self
#print axioms LogicUnity.CrossRepo.Wilken2021.one_lt_of_opow_self
#print axioms LogicUnity.CrossRepo.Wilken2021.log_omega0_of_opow_self
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_add_right
#print axioms LogicUnity.CrossRepo.Wilken2021.logend_add
#print axioms LogicUnity.CrossRepo.Wilken2021.logend_add_one
#print axioms LogicUnity.CrossRepo.Wilken2021.expoT_arg251
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.epsTail_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.log_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.logend_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.expoT_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.zetaDeg_comm
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_zetaDeg
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.zetaDeg_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.sigma_one_end
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_51
#print axioms LogicUnity.CrossRepo.Wilken2021.isSupPt_zero_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.not_isSupPt_zero_of_not_epsTail
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_51_zeta
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_51_zeta'
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_51_bar
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_51_comm
