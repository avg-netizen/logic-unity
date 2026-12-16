import LogicUnity.CrossRepo.Wilken2021BaseChange

/-!
# Wilken 2021, §2.3: `π_{σ,τ}` is a `(<, +)`-isomorphism `Tτ[σ] ≅ Tσ` (Lemma 2.44)

Clean-room, ordinal-only continuation of `Wilken2021BaseChange`.  Two ladders `Ω` (`τ = Ω 0`) and
`Ω'` (`σ = Ω' 0`); `BT Ω Ω'` is the relation `π_{σ,τ}`.

* `BT.inv_split`, `BT.inv_theta` — inversion: `π(a + p) = π a + π p` on normal forms, and
  `π(ϑₖ ξ) = ϑ'ₖ(π ξ)`, whatever derivation is given.
* `BT.add_principal`, `BT.add_dom`, `baseT_add` — **Lemma 2.44**, `+` part: for `α, β` in the
  domain, `α + β` is in the domain and `π(α + β) = π α + π β`.
* `BT.flip`, `baseT_flip` — the inverse of `π_{σ,τ}` is `π_{τ,σ}`; `BT.comp` — composition
  `π_{ρ,σ} ∘ π_{σ,τ} = π_{ρ,τ}`.
* `BT.tsub`, `BT.total` — the domain of `π_{σ,τ}` is exactly `Tτ[σ]` (Definition 2.43);
  `BT.surj` — for `σ ≤ τ` its range is all of `Tσ`; `BT.iso` packages Lemma 2.44 (order and
  bijectivity).
* `BT.par_iff` — **Lemma 2.44**, last claim: `Parτ(α) = Parσ(π_{σ,τ}(α))`.
* `par_example_atom`, `par_example_sum` — Remark 2.25.5: `Par_{ε₀}(ω + 1) = {ω + 1}`,
  `Par_{ε₀}(ε₀ + ω + 1) = {1, ω}` (here for any ladder with `ω < τ`, resp. the general shape).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Parameters: basic facts -/

section ParFacts

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)

omit L in
theorem ParMem.lt {q α : Ordinal.{0}} (h : ParMem Ω q α) : q < Ω 0 ∧ q ≠ 0 := by
  induction h with
  | atom h0 h1 => exact ⟨h1, h0⟩
  | summand _ _ _ _ ih => exact ih
  | app _ _ ih => exact ih

include L

theorem ParMem.inv_low {q α : Ordinal.{0}} (h : ParMem Ω q α) (hα : α < Ω 0) : q = α := by
  cases h with
  | atom => rfl
  | summand hτ => exact absurd hα (not_lt.2 hτ)
  | app => exact absurd hα (not_lt.2 (Omega0_le_thetaLim L _ _))

/-- A parameter of a summand `ω^e` of `ξ` is bounded by a parameter of `ξ` (equal to it when
`ξ ≥ τ`). -/
theorem ParMem.of_summand {q ξ e : Ordinal.{0}} (he : Summand e ξ) (hq : ParMem Ω q (ω ^ e)) :
    ∃ r, ParMem Ω r ξ ∧ q ≤ r ∧ (Ω 0 ≤ ξ → r = q) := by
  by_cases hξ : Ω 0 ≤ ξ
  · rcases (summand_le he).lt_or_eq with hlt | heq
    · exact ⟨q, ParMem.summand hξ he hlt hq, le_rfl, fun _ => rfl⟩
    · exact ⟨q, heq ▸ hq, le_rfl, fun _ => rfl⟩
  · have hξ' : ξ < Ω 0 := not_le.1 hξ
    have e1 : q = ω ^ e := hq.inv_low L ((summand_le he).trans_lt hξ')
    have hξ0 : ξ ≠ 0 := fun h0 => by
      have := summand_le he; rw [h0] at this
      exact opow_ne_zero e omega0_ne_zero (le_antisymm this zero_le)
    exact ⟨ξ, ParMem.atom hξ0 hξ', e1 ▸ summand_le he, fun h => absurd h hξ⟩

/-- A parameter of `a ≥ τ` is a parameter of every `x ≥ a` whose summands include those of `a`. -/
theorem ParMem.lift {q a x : Ordinal.{0}} (hq : ParMem Ω q a) (ha : Ω 0 ≤ a)
    (hS : ∀ e, Summand e a → Summand e x) (hax : a ≤ x) : ParMem Ω q x := by
  have hx : Ω 0 ≤ x := ha.trans hax
  by_cases hP : IsPrincipal (· + ·) a
  · have ha0 : a ≠ 0 := ((L.pos 0).trans_le ha).ne'
    obtain ⟨g, rfl⟩ := principal_eq_opow hP ha0
    rcases hax.lt_or_eq with hlt | heq
    · exact ParMem.summand hx (hS g (summand_opow_self g)) hlt hq
    · rw [← heq]; exact hq
  · cases hq with
    | atom _ h1 => exact absurd ha (not_le.2 h1)
    | summand _ he hlt hq' => exact ParMem.summand hx (hS _ he) (hlt.trans_le hax) hq'
    | app => exact absurd (thetaLim_principal L _ _) hP

end ParFacts

section Base

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
include L L'

/-! ### Inversion -/

theorem BT.zero : BT Ω Ω' 0 0 0 := BT.par (L.pos 0) (L'.pos 0)

omit L' in
/-- Inversion at a normal form `α = a + p` (`a ≠ 0`): `π(α) = π(a) + π(p)` with `π p ∣ π a`. -/
theorem BT.inv_split {n : ℕ} {α α' a p : Ordinal.{0}} (h : BT Ω Ω' n α α')
    (hs : IsLastSplit a p α) (ha0 : a ≠ 0) :
    ∃ n₁ n₂ a' p', BT Ω Ω' n₁ a a' ∧ BT Ω Ω' n₂ p p' ∧ α' = a' + p' ∧ p' ∣ a' := by
  cases h with
  | par hξ hξ' =>
    have h1 : a ≤ a + p := le_self_add
    have h2 : p ≤ a + p := le_add_self
    rw [← hs.1] at h1 h2
    exact ⟨0, 0, a, p, BT.par (h1.trans_lt hξ) (h1.trans_lt hξ'),
      BT.par (h2.trans_lt hξ) (h2.trans_lt hξ'), hs.1, hs.2.2.2⟩
  | @add n₁ n₂ a₀ p₀ a' p' hτ hP hp0 hdvd ha00 ha hp hd' =>
    obtain ⟨rfl, rfl⟩ := hs.unique ⟨rfl, hP, hp0, hdvd⟩
    exact ⟨n₁, n₂, a', p', ha, hp, rfl, hd'⟩
  | @theta n₁ k ξ ξ' hξd hξ =>
    exfalso
    have hP := thetaLim_principal L k ξ
    rw [hs.1] at hP
    exact not_principal_add ha0 hs.2.2.1 (le_of_dvd ha0 hs.2.2.2) hP

omit L' in
/-- Inversion at a `ϑₖ`-term: `π(ϑₖ ξ) = ϑ'ₖ(π ξ)`. -/
theorem BT.inv_theta {n k : ℕ} {ξ α' : Ordinal.{0}} (h : BT Ω Ω' n (thetaLim Ω k ξ) α')
    (hξd : ξ < thetaLimSup Ω (k + 1)) :
    ∃ m ξ', BT Ω Ω' m ξ ξ' ∧ α' = thetaLim Ω' k ξ' := by
  generalize hx : thetaLim Ω k ξ = x at h
  cases h with
  | par hlt _ => exact absurd hlt (not_lt.2 (hx ▸ Omega0_le_thetaLim L k ξ))
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' =>
    exfalso
    have hP' := thetaLim_principal L k ξ
    rw [hx] at hP'
    exact not_principal_add ha0 hp0 (le_of_dvd ha0 hdvd) hP'
  | @theta m k' ζ ζ' hζd hζ =>
    obtain ⟨rfl, rfl⟩ := thetaLim_inj L hξd hζd hx
    exact ⟨m, ζ', hζ, rfl⟩

/-! ### Additivity -/

omit L L' in
theorem principal_dvd_of_le {p x : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hp0 : p ≠ 0)
    (hx : IsPrincipal (· + ·) x) (hx0 : x ≠ 0) (h : p ≤ x) : p ∣ x := by
  obtain ⟨f, rfl⟩ := principal_eq_opow hp hp0
  obtain ⟨g, rfl⟩ := principal_eq_opow hx hx0
  exact opow_dvd_opow ω ((opow_le_opow_iff_right one_lt_omega0).1 h)

/-- Building `π(α + q)` for a normal form `α + q`. -/
theorem BT.mk_split {n m : ℕ} {α α' q q' : Ordinal.{0}} (hα : BT Ω Ω' n α α') (hq : BT Ω Ω' m q q')
    (hP : IsPrincipal (· + ·) q) (hq0 : q ≠ 0) (hdvd : q ∣ α) (hα0 : α ≠ 0) (hd' : q' ∣ α') :
    ∃ k, BT Ω Ω' k (α + q) (α' + q') := by
  by_cases hτ : Ω 0 ≤ α + q
  · exact ⟨_, BT.add hτ hP hq0 hdvd hα0 hα hq hd'⟩
  · have hlt : α + q < Ω 0 := not_le.1 hτ
    have h1 : α < Ω 0 := le_self_add.trans_lt hlt
    have h2 : q < Ω 0 := le_add_self.trans_lt hlt
    have hαf := hα.facts L L'
    have hqf := hq.facts L L'
    have e1 := hαf.2.2.2.1 h1
    have e2 := hqf.2.2.2.1 h2
    have h1' : α < Ω' 0 := e1 ▸ (hαf.2.2.1 0).1 h1
    have h2' : q < Ω' 0 := e2 ▸ (hqf.2.2.1 0).1 h2
    rw [e1, e2]
    exact ⟨0, BT.par hlt (L'.principal 0 h1' h2')⟩

/-- `π(α + q) = π α + π q` for principal `q` in the domain. -/
theorem BT.add_principal : ∀ α : Ordinal.{0}, ∀ {α' q q' : Ordinal.{0}} {n m : ℕ},
    BT Ω Ω' n α α' → BT Ω Ω' m q q' → IsPrincipal (· + ·) q → q ≠ 0 →
      ∃ k, BT Ω Ω' k (α + q) (α' + q') := by
  intro α
  induction α using WellFoundedLT.induction with
  | _ α IH => ?_
  intro α' q q' n m hα hq hP hq0
  have hqf := hq.facts L L'
  have hP' : IsPrincipal (· + ·) q' := hqf.2.2.2.2.2.1 hP
  have hq'0 : q' ≠ 0 := fun e => hq0 (hqf.2.2.2.2.1.2 e)
  have hαf := hα.facts L L'
  rcases lt_or_ge α q with hlt | hge
  · have e1 : α + q = q := isPrincipal_add_iff_add_left_eq_self.1 hP α hlt
    have e2 : α' + q' = q' :=
      isPrincipal_add_iff_add_left_eq_self.1 hP' α' ((hα.lt_iff L L' hq).1 hlt)
    rw [e1, e2]; exact ⟨m, hq⟩
  have hα0 : α ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hge).ne'
  have hα'0 : α' ≠ 0 := fun e => hα0 (hαf.2.2.2.2.1.2 e)
  have hge' : q' ≤ α' := (hq.le_iff L L' hα).1 hge
  by_cases hαP : IsPrincipal (· + ·) α
  · exact hα.mk_split L L' hq hP hq0 (principal_dvd_of_le hP hq0 hαP hα0 hge) hα0
      (principal_dvd_of_le hP' hq'0 (hαf.2.2.2.2.2.1 hαP) hα'0 hge')
  · have hs := lastSplit_spec hα0
    set a := (lastSplit α).1
    set p := (lastSplit α).2
    have ha0 : a ≠ 0 := fun e => by
      apply hαP; rw [hs.1, e, zero_add]; exact hs.2.1
    obtain ⟨n₁, n₂, a', p', ha, hp, e, hd'⟩ := hα.inv_split L hs ha0
    have hpf := hp.facts L L'
    have hpP' : IsPrincipal (· + ·) p' := hpf.2.2.2.2.2.1 hs.2.1
    have hp'0 : p' ≠ 0 := fun e => hs.2.2.1 (hpf.2.2.2.2.1.2 e)
    rcases lt_or_ge p q with hpq | hpq
    · obtain ⟨k, hk⟩ := IH a hs.lt ha hq hP hq0
      have e1 : α + q = a + q := by
        rw [hs.1, add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hP p hpq]
      have e2 : α' + q' = a' + q' := by
        rw [e, add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hP' p' ((hp.lt_iff L L' hq).1 hpq)]
      rw [e1, e2]; exact ⟨k, hk⟩
    · have hqp : q ∣ p := principal_dvd_of_le hP hq0 hs.2.1 hs.2.2.1 hpq
      have hq'p' : q' ∣ p' :=
        principal_dvd_of_le hP' hq'0 hpP' hp'0 ((hq.le_iff L L' hp).1 hpq)
      refine hα.mk_split L L' hq hP hq0 ?_ hα0 ?_
      · rw [hs.1]; exact dvd_add' (hqp.trans hs.2.2.2) hqp
      · rw [e]; exact dvd_add' (hq'p'.trans hd') hq'p'

/-- **Lemma 2.44**, `+` part: the domain of `π` is closed under `+` and `π(α + β) = π α + π β`. -/
theorem BT.add_dom : ∀ β : Ordinal.{0}, ∀ {α α' β' : Ordinal.{0}} {n m : ℕ},
    BT Ω Ω' n α α' → BT Ω Ω' m β β' → ∃ k, BT Ω Ω' k (α + β) (α' + β') := by
  intro β
  induction β using WellFoundedLT.induction with
  | _ β IH => ?_
  intro α α' β' n m hα hβ
  have hβf := hβ.facts L L'
  by_cases hβ0 : β = 0
  · have hβ'0 : β' = 0 := hβf.2.2.2.2.1.1 hβ0
    rw [hβ0, hβ'0, add_zero, add_zero]; exact ⟨n, hα⟩
  by_cases hβP : IsPrincipal (· + ·) β
  · exact BT.add_principal L L' α hα hβ hβP hβ0
  · have hs := lastSplit_spec hβ0
    set b := (lastSplit β).1
    set q := (lastSplit β).2
    have hb0 : b ≠ 0 := fun e => by
      apply hβP; rw [hs.1, e, zero_add]; exact hs.2.1
    obtain ⟨n₁, n₂, b', q', hb, hq, e, -⟩ := hβ.inv_split L hs hb0
    obtain ⟨k, hk⟩ := IH b hs.lt hα hb
    obtain ⟨k', hk'⟩ := BT.add_principal L L' (α + b) hk hq hs.2.1 hs.2.2.1
    rw [hs.1, e, ← add_assoc, ← add_assoc]
    exact ⟨k', hk'⟩

/-! ### Inverse and composition -/

/-- The inverse of `π_{σ,τ}` is `π_{τ,σ}`. -/
theorem BT.flip {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') : BT Ω' Ω n α' α := by
  induction h with
  | par hξ hξ' => exact BT.par hξ' hξ
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    have hpf := hp.facts L L'
    have hd := BT.add hτ hP hp0 hdvd ha0 ha hp hd'
    exact BT.add (hd.ge_Omega0 L L' hτ) (hpf.2.2.2.2.2.1 hP) (fun e => hp0 (hpf.2.2.2.2.1.2 e))
      hd' (fun e => ha0 ((ha.facts L L').2.2.2.2.1.2 e)) iha ihp hdvd
  | @theta n₁ k ξ ξ' hξd hξ ih => exact BT.theta (hξ.dom L L' hξd) ih

theorem baseT_flip {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') :
    baseT Ω' Ω (baseT Ω Ω' α) = α := by
  rw [baseT_eq L L' h]; exact baseT_eq L' L (h.flip L L')

/-- Composition: `π_{ρ,σ} ∘ π_{σ,τ} = π_{ρ,τ}` on the domain. -/
theorem BT.comp {Ω'' : ℕ → Ordinal.{0}} (L'' : Ladder Ω'') {n : ℕ} {α α' : Ordinal.{0}}
    (h : BT Ω Ω' n α α') : ∀ {m : ℕ} {α'' : Ordinal.{0}}, BT Ω' Ω'' m α' α'' →
      ∃ k, BT Ω Ω'' k α α'' := by
  induction h with
  | @par ξ hξ hξ' =>
    intro m α'' h2
    have h2f := h2.facts L' L''
    have e := h2f.2.2.2.1 hξ'
    rw [e]
    exact ⟨0, BT.par hξ (e ▸ (h2f.2.2.1 0).1 hξ')⟩
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    intro m α'' h2
    have hpf := hp.facts L L'
    have hs' : IsLastSplit a' p' (a' + p') :=
      ⟨rfl, hpf.2.2.2.2.2.1 hP, fun e => hp0 (hpf.2.2.2.2.1.2 e), hd'⟩
    have ha'0 : a' ≠ 0 := fun e => ha0 ((ha.facts L L').2.2.2.2.1.2 e)
    obtain ⟨m₁, m₂, a'', p'', ha2, hp2, e, hd''⟩ := h2.inv_split L' hs' ha'0
    obtain ⟨k₁, hk₁⟩ := iha ha2
    obtain ⟨k₂, hk₂⟩ := ihp hp2
    rw [e]
    exact ⟨_, BT.add hτ hP hp0 hdvd ha0 hk₁ hk₂ hd''⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    intro m α'' h2
    obtain ⟨m', ξ'', hξ2, e⟩ := h2.inv_theta L' (hξ.dom L L' hξd)
    obtain ⟨k', hk'⟩ := ih hξ2
    rw [e]
    exact ⟨_, BT.theta hξd hk'⟩

/-! ### The domain is `Tτ[σ]`, the range is `Tσ` -/

omit L' in
/-- The domain of `π_{σ,τ}` lies in `Tτ[σ]`. -/
theorem BT.tsub {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') : TSub Ω (Ω' 0) α := by
  induction h with
  | par hξ hξ' => exact ⟨TLim.lowΩ hξ, fun q hq => (ParMem.inv_low L hq hξ) ▸ hξ'⟩
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    refine ⟨TLim.add iha.1 ihp.1, fun q hq => ?_⟩
    change ParMem Ω q (a + p) at hq
    generalize hx : a + p = x at hq
    cases hq with
    | atom _ h1 => rw [← hx] at h1; exact absurd hτ (not_le.2 h1)
    | @summand _ e _ he _ hq' =>
      rw [← hx] at he
      rcases summand_add he with he' | he'
      · obtain ⟨r, hr, hqr, -⟩ := ParMem.of_summand L he' hq'
        exact hqr.trans_lt (iha.2 r hr)
      · rw [summand_principal hP he'] at hq'
        exact ihp.2 q hq'
    | @app k ζ hζd _ =>
      exfalso
      have hP' := thetaLim_principal L k ζ
      rw [← hx] at hP'
      exact not_principal_add ha0 hp0 (le_of_dvd ha0 hdvd) hP'
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    have hξ2 : ξ < Ω (k + 2) := ((lt_thetaLimSup_iff_TLim L).1 hξd).2
    refine ⟨TLim.high (Nat.zero_le k) hξ2 ih.1, fun q hq => ?_⟩
    change ParMem Ω q (thetaLim Ω k ξ) at hq
    generalize hx : thetaLim Ω k ξ = x at hq
    cases hq with
    | atom _ h1 => rw [← hx] at h1; exact absurd h1 (not_lt.2 (Omega0_le_thetaLim L k ξ))
    | summand _ he hlt _ =>
      rw [← hx] at he hlt
      rw [summand_principal (thetaLim_principal L k ξ) he] at hlt
      exact absurd hlt (lt_irrefl _)
    | @app k' ζ hζd hq' =>
      obtain ⟨rfl, rfl⟩ := thetaLim_inj L hξd hζd hx
      exact ih.2 q hq'

/-- Reconstruction: if every normal-form summand of `x` is in the domain, so is `x`. -/
theorem BT.recon : ∀ x : Ordinal.{0}, (∀ e, Summand e x → ∃ n x', BT Ω Ω' n (ω ^ e) x') →
    ∃ n x', BT Ω Ω' n x x' := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x IH => ?_
  intro hS
  by_cases hx0 : x = 0
  · exact ⟨0, 0, by rw [hx0]; exact BT.zero L L'⟩
  by_cases hxP : IsPrincipal (· + ·) x
  · obtain ⟨g, rfl⟩ := principal_eq_opow hxP hx0
    exact hS g (summand_opow_self g)
  · have hs := lastSplit_spec hx0
    have ha0 : (lastSplit x).1 ≠ 0 := fun e => by
      apply hxP; rw [hs.1, e, zero_add]; exact hs.2.1
    obtain ⟨n, a', ha⟩ := IH _ hs.lt fun e he => hS e (hs.summand he)
    obtain ⟨g, hg⟩ := principal_eq_opow hs.2.1 hs.2.2.1
    obtain ⟨m, p', hp⟩ := hS g (by rw [hs.1, ← hg]; exact summand_add_opow _ g)
    rw [hg] at hp
    obtain ⟨k, hk⟩ := BT.add_principal L L' _ ha hp hs.2.1 hs.2.2.1
    rw [hs.1]
    exact ⟨k, _, hk⟩

theorem BT.total_summand {α : Ordinal.{0}} (hT : TLim Ω 0 α) :
    ∀ e, Summand e α → (∀ q, ParMem Ω q (ω ^ e) → q < Ω' 0) →
      ∃ n x', BT Ω Ω' n (ω ^ e) x' := by
  induction hT with
  | @lowΩ ξ hξ =>
    intro e he hpar
    have hlt : ω ^ e < Ω 0 := (summand_le he).trans_lt hξ
    have h0 : ω ^ e ≠ 0 := opow_ne_zero e omega0_ne_zero
    exact ⟨0, _, BT.par hlt (hpar _ (ParMem.atom h0 hlt))⟩
  | add _ _ ih₁ ih₂ =>
    intro e he hpar
    rcases summand_add he with h | h
    · exact ih₁ e h hpar
    · exact ih₂ e h hpar
  | @high k ξ _ hξ hξT ih =>
    intro e he hpar
    have hξd : ξ < thetaLimSup Ω (k + 1) :=
      (lt_thetaLimSup_iff_TLim L).2 ⟨TLim_mono L hξT (k + 1) (Nat.zero_le _), hξ⟩
    have he' := summand_principal (thetaLim_principal L k ξ) he
    rw [he'] at hpar ⊢
    obtain ⟨n, ξ', hξ'⟩ := BT.recon L L' ξ fun e' he'' => ih e' he'' fun q hq => by
      obtain ⟨r, hr, hqr, -⟩ := ParMem.of_summand L he'' hq
      exact hqr.trans_lt (hpar r (ParMem.app hξd hr))
    exact ⟨_, _, BT.theta hξd hξ'⟩

/-- The domain of `π_{σ,τ}` is all of `Tτ[σ]` (Definition 2.43). -/
theorem BT.total {α : Ordinal.{0}} (h : TSub Ω (Ω' 0) α) : ∃ n α', BT Ω Ω' n α α' :=
  BT.recon L L' α fun e he => BT.total_summand L L' h.1 e he fun q hq => by
    obtain ⟨r, hr, hqr, -⟩ := ParMem.of_summand L he hq
    exact hqr.trans_lt (h.2 r hr)

/-- For `σ ≤ τ`, every element of `Tσ` is a `π_{σ,τ}`-image. -/
theorem BT.surj (hστ : Ω' 0 ≤ Ω 0) {α' : Ordinal.{0}} (h : TLim Ω' 0 α') :
    ∃ n α, BT Ω Ω' n α α' := by
  obtain ⟨n, α, hα⟩ := BT.total L' L (α := α') ⟨h, fun q hq => (ParMem.lt hq).1.trans_le hστ⟩
  exact ⟨n, α, hα.flip L' L⟩

/-- **Lemma 2.44**, packaged: for `σ ≤ τ`, `π_{σ,τ}` is an order isomorphism from `Tτ[σ]` onto
`Tσ` that is additive. -/
theorem BT.iso (hστ : Ω' 0 ≤ Ω 0) :
    (∀ α, TSub Ω (Ω' 0) α ↔ ∃ n α', BT Ω Ω' n α α') ∧
    (∀ α', TLim Ω' 0 α' ↔ ∃ n α, BT Ω Ω' n α α') ∧
    (∀ {i j α α' β β'}, BT Ω Ω' i α α' → BT Ω Ω' j β β' →
      (α < β ↔ α' < β') ∧ ∃ k, BT Ω Ω' k (α + β) (α' + β')) :=
  ⟨fun _ => ⟨BT.total L L', fun ⟨_, _, h⟩ => h.tsub L⟩,
   fun _ => ⟨BT.surj L L' hστ, fun ⟨_, _, h⟩ => (h.facts L L').2.1⟩,
   fun hα hβ => ⟨hα.lt_iff L L' hβ, BT.add_dom L L' _ hα hβ⟩⟩

theorem baseT_add {i j : ℕ} {α α' β β' : Ordinal.{0}} (hα : BT Ω Ω' i α α')
    (hβ : BT Ω Ω' j β β') : baseT Ω Ω' (α + β) = baseT Ω Ω' α + baseT Ω Ω' β := by
  obtain ⟨k, hk⟩ := BT.add_dom L L' _ hα hβ
  rw [baseT_eq L L' hk, baseT_eq L L' hα, baseT_eq L L' hβ]

theorem baseT_theta {n k : ℕ} {ξ ξ' : Ordinal.{0}} (hξ : BT Ω Ω' n ξ ξ')
    (hξd : ξ < thetaLimSup Ω (k + 1)) :
    baseT Ω Ω' (thetaLim Ω k ξ) = thetaLim Ω' k (baseT Ω Ω' ξ) := by
  rw [baseT_eq L L' (BT.theta hξd hξ), baseT_eq L L' hξ]

/-! ### `Parτ(α) = Parσ(π α)` -/

omit L L' in
/-- `Par(a + p) = Par(a) ∪ Par(p)` for a normal form `a + p ≥ τ`. -/
theorem parMem_split_iff {Θ : ℕ → Ordinal.{0}} (LΘ : Ladder Θ) {q a p : Ordinal.{0}}
    (hτ : Θ 0 ≤ a + p) (hP : IsPrincipal (· + ·) p) (hp0 : p ≠ 0) (hdvd : p ∣ a) (ha0 : a ≠ 0) :
    ParMem Θ q (a + p) ↔ ParMem Θ q a ∨ ParMem Θ q p := by
  have hpa : p ≤ a := le_of_dvd ha0 hdvd
  have haτ : Θ 0 ≤ a := by
    by_contra h
    have h1 : a < Θ 0 := not_le.1 h
    exact absurd hτ (not_le.2 (LΘ.principal 0 h1 (hpa.trans_lt h1)))
  constructor
  · intro hq
    generalize hx : a + p = x at hq
    cases hq with
    | atom _ h1 => rw [← hx] at h1; exact absurd hτ (not_le.2 h1)
    | @summand _ e _ he _ hq' =>
      rw [← hx] at he
      rcases summand_add he with he' | he'
      · obtain ⟨r, hr, -, hrq⟩ := ParMem.of_summand LΘ he' hq'
        exact Or.inl (hrq haτ ▸ hr)
      · rw [summand_principal hP he'] at hq'
        exact Or.inr hq'
    | @app k ζ hζd _ =>
      exfalso
      have hP' := thetaLim_principal LΘ k ζ
      rw [← hx] at hP'
      exact not_principal_add ha0 hp0 hpa hP'
  · rintro (hq | hq)
    · exact hq.lift LΘ haτ (fun e he => summand_add_of_dvd hP hp0 hdvd he) le_self_add
    · obtain ⟨g, rfl⟩ := principal_eq_opow hP hp0
      exact ParMem.summand hτ (summand_add_opow a g)
        (hpa.trans_lt (lt_add_of_pos_right a (opow_pos g omega0_pos))) hq

omit L L' in
/-- `Par(ϑₖ ξ) = Par(ξ)`. -/
theorem parMem_theta_iff {Θ : ℕ → Ordinal.{0}} (LΘ : Ladder Θ) {q ξ : Ordinal.{0}} {k : ℕ}
    (hξd : ξ < thetaLimSup Θ (k + 1)) : ParMem Θ q (thetaLim Θ k ξ) ↔ ParMem Θ q ξ := by
  refine ⟨fun hq => ?_, fun hq => ParMem.app hξd hq⟩
  generalize hx : thetaLim Θ k ξ = x at hq
  cases hq with
  | atom _ h1 => rw [← hx] at h1; exact absurd h1 (not_lt.2 (Omega0_le_thetaLim LΘ k ξ))
  | summand _ he hlt _ =>
    rw [← hx] at he hlt
    rw [summand_principal (thetaLim_principal LΘ k ξ) he] at hlt
    exact absurd hlt (lt_irrefl _)
  | @app k' ζ hζd hq' =>
    obtain ⟨rfl, rfl⟩ := thetaLim_inj LΘ hξd hζd hx
    exact hq'

/-- **Lemma 2.44**, last claim: `Parτ(α) = Parσ(π_{σ,τ}(α))`. -/
theorem BT.par_iff {n : ℕ} {α α' : Ordinal.{0}} (h : BT Ω Ω' n α α') (q : Ordinal.{0}) :
    ParMem Ω q α ↔ ParMem Ω' q α' := by
  induction h with
  | @par ξ hξ hξ' =>
    constructor
    · intro hq
      have e := ParMem.inv_low L hq hξ
      subst e
      exact ParMem.atom (ParMem.lt hq).2 hξ'
    · intro hq
      have e := ParMem.inv_low L' hq hξ'
      subst e
      exact ParMem.atom (ParMem.lt hq).2 hξ
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    have hpf := hp.facts L L'
    have hd := BT.add hτ hP hp0 hdvd ha0 ha hp hd'
    rw [parMem_split_iff L hτ hP hp0 hdvd ha0,
      parMem_split_iff L' (hd.ge_Omega0 L L' hτ) (hpf.2.2.2.2.2.1 hP)
        (fun e => hp0 (hpf.2.2.2.2.1.2 e)) hd' (fun e => ha0 ((ha.facts L L').2.2.2.2.1.2 e)),
      iha, ihp]
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    rw [parMem_theta_iff L hξd, parMem_theta_iff L' (hξ.dom L L' hξd), ih]

end Base

/-! ### Remark 2.25.5 -/

section Examples

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

/-- `Parτ(ω + 1) = {ω + 1}` when `ω + 1 < τ` (Wilken: `Par_{ε₀}(ω + 1) = {ω + 1}`). -/
theorem par_example_atom (hτ : ω + 1 < Ω 0) (q : Ordinal.{0}) :
    ParMem Ω q (ω + 1) ↔ q = ω + 1 :=
  ⟨fun h => h.inv_low L hτ, fun h => by
    subst h
    exact ParMem.atom ((zero_lt_one.trans_le (le_add_self : (1 : Ordinal.{0}) ≤ ω + 1)).ne') hτ⟩

/-- `Parτ(τ' + ω + 1) = {ω, 1}` for a principal `τ' ≥ τ` with no parameters and `ω < τ`
(Wilken: `Par_{ε₀}(ε₀ + ω + 1) = {1, ω}`, `τ' = ε₀ = ϑ_{ε₀}(0)`). -/
theorem par_example_sum {t : Ordinal.{0}} (ht : Ω 0 ≤ t) (htP : IsPrincipal (· + ·) t)
    (hωt : ω < t) (hωτ : ω < Ω 0) (hpar : ∀ q, ¬ ParMem Ω q t) (q : Ordinal.{0}) :
    ParMem Ω q (t + ω + 1) ↔ q = ω ∨ q = 1 := by
  have hω0 : (ω : Ordinal.{0}) ≠ 0 := omega0_ne_zero
  have h1P : IsPrincipal (· + ·) (1 : Ordinal.{0}) := by
    rw [← opow_zero ω]; exact isPrincipal_add_omega0_opow 0
  have hωP : IsPrincipal (· + ·) (ω : Ordinal.{0}) := by
    rw [← opow_one ω]; exact isPrincipal_add_omega0_opow 1
  have ht0 : t ≠ 0 := ((L.pos 0).trans_le ht).ne'
  have hωdvd : ω ∣ t := principal_dvd_of_le hωP hω0 htP ht0 hωt.le
  have h1lt : (1 : Ordinal.{0}) < Ω 0 := one_lt_omega0.trans hωτ
  rw [parMem_split_iff L (ht.trans (le_self_add.trans le_self_add)) h1P one_ne_zero (one_dvd _)
      (fun e => ht0 (le_antisymm (le_self_add.trans_eq e) zero_le)),
    parMem_split_iff L (ht.trans le_self_add) hωP hω0 hωdvd ht0]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h (hpar q)
    · exact Or.inl (h.inv_low L hωτ)
    · exact Or.inr (h.inv_low L h1lt)
  · rintro (rfl | rfl)
    · exact Or.inl (Or.inr (ParMem.atom hω0 hωτ))
    · exact Or.inr (ParMem.atom one_ne_zero h1lt)

end Examples

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.ParMem.lt
#print axioms LogicUnity.CrossRepo.Wilken2021.ParMem.inv_low
#print axioms LogicUnity.CrossRepo.Wilken2021.ParMem.of_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.ParMem.lift
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.zero
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.inv_split
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.inv_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.principal_dvd_of_le
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.mk_split
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.add_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.add_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.flip
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_flip
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.comp
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.tsub
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.recon
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.total_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.total
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.surj
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.iso
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_add
#print axioms LogicUnity.CrossRepo.Wilken2021.baseT_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.parMem_split_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.parMem_theta_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.BT.par_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.par_example_atom
#print axioms LogicUnity.CrossRepo.Wilken2021.par_example_sum
