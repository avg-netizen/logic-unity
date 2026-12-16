import LogicUnity.CrossRepo.Wilken2021BaseFine

/-!
# Wilken 2021, §2.3: `Tτ↾α`, the cofinality operators `ι_{τ,α}`, `λ^τ_α` (Def 2.45, Lemmas 2.46–2.48)

Clean-room, ordinal-only.  `Ω` is the ladder of `Tτ` (`τ = Ω 0`); for the cofinality operator at
`α` a second ladder `Ωα` with `Ωα 0 = α` is fixed.  As for `BT`, every structural theorem is proved
for an **arbitrary** ladder `Ωα` over `α` (Wilken's `Ωα_{k+1}` are the least regular cardinals above
`card α`; nothing about them beyond `Ladder Ωα` is used).

* `TRestr Ω α β` — **Definition 2.45** `β ∈ Tτ↾α`: `β ∈ Tτ` and `β^{*τ} < α`, with `β^{*τ} = β*₀ =
  starLim Ω 0 β` (Def 2.23, Remark 2.27.2).  `TRestr_iff_lt` — footnote 1: below `Ω₁`, `Tτ↾α`
  is exactly `α` (it contains no `ϑτ`-term `≥ α`).
* `IT Ω Ωα n β β'` — **Definition 2.45** `ι_{τ,α}(β) = β'` (derivation size `n`): parameters
  `ξ < α` are kept, normal-form sums go to normal-form sums, `ϑ_{k+1}(ξ) ↦ ϑ^α_k(ι ξ)`.
  `iotaT Ω Ωα` is the function `ι_{τ,α}`, `iotaInv Ω Ωα` its inverse.
* **Lemma 2.46(a)**: `IT.lt_iff` (order), `IT.unique`, `IT.inj`, `IT.add_dom` (`+`), `IT.tsub` /
  `IT.total` (domain `= Tτ↾α`), `IT.surj` (range `= Tα`), `iotaInv_iotaT`, `iotaT_iotaInv`,
  `IT.iso`.  `iotaT_argD_bounds`: `α ≤ ι_{τ,α}(Δ) < Ωα₁` (the bound `ι(Δ) < α⁺` is open).
* **Lemma 2.47**: `lemma_2_47_rel`, `lemma_2_47` (`ι_{τ,γ} = π_{γ,α} ∘ ι_{τ,α}` on `Tτ↾γ`),
  `lemma_2_47_image` (the image of `ι_{τ,α}↾Tτ↾γ` is `Tα[γ]`).
* `alphaPlus Ω α = α⁺ = ϑτ(Δ + η + 1)`, `lt_alphaPlus`.
* `lambdaOp Ω Ωα α = λ^τ_α`, `IsLimP` (`α ∈ L`).  **Lemma 2.48(a)** `lambdaOp_eq_zero_iff`;
  **2.48(b)** `lambdaOp_lt_alphaPlus` (unconditional for `α ∉ E`; for `α ∈ E` from the open bound
  `ι(Δ) < α⁺`); **2.48(e)** for `α ∉ E`: `lambdaOp_base_comm`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Definitions -/

/-- **Definition 2.45**: the restriction `Tτ↾α = {β ∈ Tτ | β^{*τ} < α}`. -/
def TRestr (Ω : ℕ → Ordinal.{0}) (α β : Ordinal.{0}) : Prop :=
  TLim Ω 0 β ∧ starLim Ω 0 β < α

/-- **Definition 2.45**, `ι_{τ,α}` as a relation with derivation size: `IT Ω Ωα n β β'` says
`ι_{τ,α}(β) = β'` (`τ = Ω 0`, `α = Ωα 0`).  Ordinals `ξ < α` become parameters, normal-form sums are
mapped homomorphically (recording that the image is again a normal form), and `ϑ_{k+1}` of the
`Ω`-system is replaced by `ϑ_k` of the `Ωα`-system. -/
inductive IT (Ω Ωα : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0} → Ordinal.{0} → Prop
  | par {ξ : Ordinal.{0}} : ξ < Ωα 0 → IT Ω Ωα 0 ξ ξ
  | add {n m : ℕ} {a p a' p' : Ordinal.{0}} : Ωα 0 ≤ a + p → IsPrincipal (· + ·) p → p ≠ 0 →
      p ∣ a → a ≠ 0 → IT Ω Ωα n a a' → IT Ω Ωα m p p' → p' ∣ a' →
      IT Ω Ωα (n + m + 1) (a + p) (a' + p')
  | theta {n k : ℕ} {ξ ξ' : Ordinal.{0}} : ξ < thetaLimSup Ω (k + 2) → IT Ω Ωα n ξ ξ' →
      IT Ω Ωα (n + 1) (thetaLim Ω (k + 1) ξ) (thetaLim Ωα k ξ')

/-- The function `ι_{τ,α}` (junk `0` off `Tτ↾α`). -/
noncomputable def iotaT (Ω Ωα : ℕ → Ordinal.{0}) (β : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ β' n, IT Ω Ωα n β β' then Classical.choose h else 0

/-- The inverse `ι_{τ,α}⁻¹ : Tα → Tτ↾α` (junk `0` off `Tα`). -/
noncomputable def iotaInv (Ω Ωα : ℕ → Ordinal.{0}) (β' : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if h : ∃ β n, IT Ω Ωα n β β' then Classical.choose h else 0

/-- `α⁺ = ϑτ(Δ + η + 1)` for `α = ϑτ(Δ + η)`. -/
noncomputable def alphaPlus (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  thetaLim Ω 0 (arg0 Ω α + 1)

/-- **Definition 2.45**: `λ^τ_α = ι_{τ,α}(Δ) + ζ^τ_α` if `α ∈ E` (i.e. `Δ ≠ 0`), else `ζ^τ_α`. -/
noncomputable def lambdaOp (Ω Ωα : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} := by
  classical
  exact if argD Ω α ≠ 0 then iotaT Ω Ωα (argD Ω α) + zetaDeg Ω α else zetaDeg Ω α

/-- `α ∈ L`: `α` is a limit of additive principal numbers, i.e. `α = ω^e` with `e` a limit. -/
def IsLimP (α : Ordinal.{0}) : Prop := ∃ e : Ordinal.{0}, α = ω ^ e ∧ Order.IsSuccLimit e

private theorem principal_one : IsPrincipal (· + ·) (1 : Ordinal.{0}) := by
  rw [← opow_zero ω]; exact isPrincipal_add_omega0_opow 0

/-! ### Lemma 2.46(a): `ι_{τ,α}` is a `(<, +)`-isomorphism `Tτ↾α ≅ Tα` -/

section Iota

variable {Ω Ωα : ℕ → Ordinal.{0}} (L : Ladder Ω) (Lα : Ladder Ωα) (hα : Ωα 0 < oneInf Ω)
include L Lα hα

/-- Invariants of `ι` needing no comparison.  The fifth conjunct is the gap of footnote 1: no
element of the domain lies in `[α, Ω₁)`. -/
theorem IT.facts {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') :
    TLim Ω 0 β ∧ TLim Ωα 0 β' ∧ (∀ k, β < Ω (k + 1) ↔ β' < Ωα k) ∧ (β < Ωα 0 → β' = β) ∧
      (β < Ω 1 → β < Ωα 0) ∧ (β = 0 ↔ β' = 0) ∧
      (IsPrincipal (· + ·) β ↔ IsPrincipal (· + ·) β') := by
  have hα1 : Ωα 0 < Ω 1 := hα.trans (oneInf_lt L)
  induction h with
  | @par ξ hξ =>
    exact ⟨(TLim_zero_iff_lt_oneInf L (hξ.trans hα1)).2 (hξ.trans hα), TLim.lowΩ hξ,
      fun k => iff_of_true ((hξ.trans hα1).trans_le (L.strictMono.monotone (by omega)))
        (hξ.trans_le (Lα.strictMono.monotone (Nat.zero_le k))), fun _ => rfl, fun _ => hξ,
      Iff.rfl, Iff.rfl⟩
  | @add n m a p a' p' hτ hP hp0 hdvd ha0 _ _ hd' iha ihp =>
    obtain ⟨haT, haT', halvl, -, hagap, ha0', -⟩ := iha
    obtain ⟨hpT, hpT', hplvl, -, hpgap, hp0', -⟩ := ihp
    have hpa : p ≤ a := le_of_dvd ha0 hdvd
    have ha'0 : a' ≠ 0 := fun e => ha0 (ha0'.2 e)
    have hp'0 : p' ≠ 0 := fun e => hp0 (hp0'.2 e)
    have hp'a' : p' ≤ a' := le_of_dvd ha'0 hd'
    refine ⟨TLim.add haT hpT, TLim.add haT' hpT', fun k => ?_, fun h => absurd hτ (not_le.2 h),
      fun h => ?_, iff_of_false (fun e => hp0 (le_antisymm (le_add_self.trans_eq e) zero_le))
        (fun e => hp'0 (le_antisymm (le_add_self.trans_eq e) zero_le)),
      iff_of_false (not_principal_add ha0 hp0 hpa) (not_principal_add ha'0 hp'0 hp'a')⟩
    · rw [add_lt_principal_iff (L.principal (k + 1)), add_lt_principal_iff (Lα.principal k),
        halvl k, hplvl k]
    · rw [add_lt_principal_iff (L.principal 1)] at h
      exact Lα.principal 0 (hagap h.1) (hpgap h.2)
  | @theta n k ξ ξ' hξd _ ih =>
    obtain ⟨hξT, hξT', hξlvl, -, -, -, -⟩ := ih
    have hξ3 : ξ < Ω (k + 1 + 2) := ((lt_thetaLimSup_iff_TLim (k := k + 1) L).1 hξd).2
    have hξ'2 : ξ' < Ωα (k + 2) := (hξlvl (k + 2)).1 hξ3
    have hξ'd : ξ' < thetaLimSup Ωα (k + 1) := TLim_dom Lα hξT' (Nat.zero_le k) hξ'2
    have hge : Ω 1 ≤ thetaLim Ω (k + 1) ξ :=
      (L.strictMono.monotone (by omega : 1 ≤ k + 1)).trans (Omega_le_thetaLim L (k + 1) ξ)
    refine ⟨TLim.high (Nat.zero_le _) hξ3 hξT, TLim.high (Nat.zero_le k) hξ'2 hξT', fun j => ?_,
      fun h => absurd (h.trans hα1) (not_lt.2 hge), fun h => absurd h (not_lt.2 hge),
      iff_of_false (thetaLim_pos L _ ξ).ne' (thetaLim_pos Lα k ξ').ne',
      iff_of_true (thetaLim_principal L _ ξ) (thetaLim_principal Lα k ξ')⟩
    rw [lt_Omega_iff_of_level L (Omega_le_thetaLim L (k + 1) ξ) (thetaLim_lt (k := k + 1) L hξd),
      lt_Omega_iff_of_level Lα (Omega_le_thetaLim Lα k ξ') (thetaLim_lt Lα hξ'd)]
    omega

/-- `ι` maps the domain of `ϑ_{k+1}` into the domain of `ϑ^α_k`. -/
theorem IT.dom {n k : ℕ} {ξ ξ' : Ordinal.{0}} (h : IT Ω Ωα n ξ ξ')
    (hξd : ξ < thetaLimSup Ω (k + 2)) : ξ' < thetaLimSup Ωα (k + 1) := by
  obtain ⟨-, hξT', hξlvl, -⟩ := h.facts L Lα hα
  exact TLim_dom Lα hξT' (Nat.zero_le k)
    ((hξlvl (k + 2)).1 ((lt_thetaLimSup_iff_TLim (k := k + 1) L).1 hξd).2)

theorem IT.window {n m : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') :
    (IsPrincipal (· + ·) β ∧ Ω (m + 1) ≤ β ∧ β < Ω (m + 1 + 1)) ↔
      (IsPrincipal (· + ·) β' ∧ Ωα m ≤ β' ∧ β' < Ωα (m + 1)) := by
  obtain ⟨-, -, hlvl, -, -, -, hpr⟩ := h.facts L Lα hα
  rw [hpr, ← not_lt, ← not_lt, hlvl m, hlvl (m + 1)]

/-- Domain elements `≥ α` are `≥ Ω₁`, and their images are `≥ α`. -/
theorem IT.ge_alpha {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') (hβ : Ωα 0 ≤ β) :
    Ω 1 ≤ β ∧ Ωα 0 ≤ β' := by
  obtain ⟨-, -, hlvl, -, hgap, -⟩ := h.facts L Lα hα
  have h1 : Ω 1 ≤ β := not_lt.1 fun h' => not_lt.2 hβ (hgap h')
  exact ⟨h1, not_lt.1 fun h' => not_lt.2 h1 ((hlvl 0).2 h')⟩

/-- `ι` maps `P_{m+1}`-elements (principal `Sub_{j+1}`-subterms) to `P^α_m`-elements. -/
theorem IT.sub_fwd {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') {j m : ℕ} :
    ∀ {γ}, γ ∈ PSet Ω (j + 1) (m + 1) β →
      ∃ i ≤ n, ∃ γ', IT Ω Ωα i γ γ' ∧ γ' ∈ PSet Ωα j m β' := by
  have hα1 : Ωα 0 < Ω 1 := hα.trans (oneInf_lt L)
  induction h with
  | @par ξ hξ =>
    intro γ hγ
    exfalso
    have hξ1 : ∀ i, ξ < Ω (i + 1) := fun i =>
      (hξ.trans hα1).trans_le (L.strictMono.monotone (by omega))
    exact absurd hγ.2.2.1 (not_le.2 ((Sub.le_of_lt_Omega L hγ.1 (hξ1 j)).trans_lt (hξ1 m)))
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    intro γ hγ
    have hpf := hp.facts L Lα hα
    have hP' : IsPrincipal (· + ·) p' := hpf.2.2.2.2.2.2.1 hP
    have hp'0 : p' ≠ 0 := fun e => hp0 (hpf.2.2.2.2.2.1.2 e)
    rcases Sub.add_cases L hγ.1 with e | hs | hs
    · subst e
      have hd := IT.add hτ hP hp0 hdvd ha0 ha hp hd'
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L Lα hα).1 hγ.2⟩
    · obtain ⟨i, hi, γ', hbt, hγ'⟩ := iha ⟨hs, hγ.2⟩
      refine ⟨i, by omega, γ', hbt, Sub.of_summands_subset Lα
        (fun e he => summand_add_of_dvd hP' hp'0 hd' he) hγ'.1 hγ'.2.1
        ((Lα.pos m).trans_le hγ'.2.2.1).ne', hγ'.2⟩
    · obtain ⟨i, hi, γ', hbt, hγ'⟩ := ihp ⟨hs, hγ.2⟩
      refine ⟨i, by omega, γ', hbt, Sub.of_summands_subset Lα
        (fun e he => summand_lift_end hP' hp'0 he) hγ'.1 hγ'.2.1
        ((Lα.pos m).trans_le hγ'.2.2.1).ne', hγ'.2⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    intro γ hγ
    rcases Sub.app_cases (k := k + 1) L hγ.1 hξd with e | ⟨hjk, hs⟩
    · subst e
      have hd := IT.theta hξd hξ
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L Lα hα).1 hγ.2⟩
    · obtain ⟨i, hi, γ', hbt, hγ'⟩ := ih ⟨hs, hγ.2⟩
      exact ⟨i, by omega, γ', hbt, Sub.app (by omega) (hξ.dom L Lα hα hξd) hγ'.1, hγ'.2⟩

/-- Every `P^α_m`-element of `ι(β)` is the image of a `P_{m+1}`-element of `β`. -/
theorem IT.sub_bwd {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') {j m : ℕ} :
    ∀ {γ'}, γ' ∈ PSet Ωα j m β' →
      ∃ i ≤ n, ∃ γ, IT Ω Ωα i γ γ' ∧ γ ∈ PSet Ω (j + 1) (m + 1) β := by
  induction h with
  | @par ξ hξ =>
    intro γ' hγ'
    exfalso
    have h1 := Sub.le_of_lt_Omega Lα hγ'.1 (hξ.trans_le (Lα.strictMono.monotone (Nat.zero_le j)))
    exact absurd hγ'.2.2.1
      (not_le.2 (h1.trans_lt (hξ.trans_le (Lα.strictMono.monotone (Nat.zero_le m)))))
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    intro γ' hγ'
    rcases Sub.add_cases Lα hγ'.1 with e | hs | hs
    · subst e
      have hd := IT.add hτ hP hp0 hdvd ha0 ha hp hd'
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L Lα hα).2 hγ'.2⟩
    · obtain ⟨i, hi, γ, hbt, hγ⟩ := iha ⟨hs, hγ'.2⟩
      refine ⟨i, by omega, γ, hbt, Sub.of_summands_subset L
        (fun e he => summand_add_of_dvd hP hp0 hdvd he) hγ.1 hγ.2.1
        ((L.pos (m + 1)).trans_le hγ.2.2.1).ne', hγ.2⟩
    · obtain ⟨i, hi, γ, hbt, hγ⟩ := ihp ⟨hs, hγ'.2⟩
      refine ⟨i, by omega, γ, hbt, Sub.of_summands_subset L
        (fun e he => summand_lift_end hP hp0 he) hγ.1 hγ.2.1
        ((L.pos (m + 1)).trans_le hγ.2.2.1).ne', hγ.2⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    intro γ' hγ'
    rcases Sub.app_cases Lα hγ'.1 (hξ.dom L Lα hα hξd) with e | ⟨hjk, hs⟩
    · subst e
      have hd := IT.theta hξd hξ
      exact ⟨_, le_rfl, _, hd, Sub.refl, (hd.window L Lα hα).2 hγ'.2⟩
    · obtain ⟨i, hi, γ, hbt, hγ⟩ := ih ⟨hs, hγ'.2⟩
      exact ⟨i, by omega, γ, hbt, Sub.app (k := k + 1) (by omega) hξd hγ.1, hγ.2⟩

/-- **Lemma 2.46(a)**, order part: `ι_{τ,α}` preserves and reflects `<`.  Induction on the sum of
the derivation sizes, with Lemma 2.26 in both systems (`ϑ_{k+1}` against `ϑ^α_k`). -/
theorem IT.lt_iff_aux : ∀ N i j, i + j = N → ∀ {β β' γ γ' : Ordinal.{0}},
    IT Ω Ωα i β β' → IT Ω Ωα j γ γ' → (β < γ ↔ β' < γ') := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH => ?_
  intro i j hN β β' γ γ' hβ hγ
  have IH' : ∀ {i' j' : ℕ}, i' + j' < N → ∀ {x x' y y' : Ordinal.{0}},
      IT Ω Ωα i' x x' → IT Ω Ωα j' y y' → (x < y ↔ x' < y') :=
    fun h => IH _ h _ _ rfl
  have hβf := hβ.facts L Lα hα
  have hγf := hγ.facts L Lα hα
  rcases lt_or_ge β (Ωα 0) with hβα | hβα
  · have e := hβf.2.2.2.1 hβα
    rcases lt_or_ge γ (Ωα 0) with hγα | hγα
    · rw [e, hγf.2.2.2.1 hγα]
    · rw [e]
      exact iff_of_true (hβα.trans_le hγα) (hβα.trans_le (hγ.ge_alpha L Lα hα hγα).2)
  rcases lt_or_ge γ (Ωα 0) with hγα | hγα
  · rw [hγf.2.2.2.1 hγα]
    exact iff_of_false (not_lt.2 (hγα.le.trans hβα))
      (not_lt.2 (hγα.le.trans (hβ.ge_alpha L Lα hα hβα).2))
  cases hβ with
  | par hx => exact absurd hβα (not_le.2 hx)
  | @add n₁ m₁ a p a' p' hτa hP hp0 hdvd ha0 ha hp hd' =>
    have hpf := hp.facts L Lα hα
    have hsa : IsLastSplit a p (a + p) := ⟨rfl, hP, hp0, hdvd⟩
    have hsa' : IsLastSplit a' p' (a' + p') :=
      ⟨rfl, hpf.2.2.2.2.2.2.1 hP, fun e => hp0 (hpf.2.2.2.2.2.1.2 e), hd'⟩
    have ha'0 : a' ≠ 0 := fun e => ha0 ((ha.facts L Lα hα).2.2.2.2.2.1.2 e)
    have hβd := IT.add hτa hP hp0 hdvd ha0 ha hp hd'
    cases hγ with
    | par hy => exact absurd hγα (not_le.2 hy)
    | @add n₂ m₂ b q b' q' hτb hQ hq0 hdvdb hb0 hb hq hdb' =>
      have hqf := hq.facts L Lα hα
      have hsb : IsLastSplit b q (b + q) := ⟨rfl, hQ, hq0, hdvdb⟩
      have hsb' : IsLastSplit b' q' (b' + q') :=
        ⟨rfl, hqf.2.2.2.2.2.2.1 hQ, fun e => hq0 (hqf.2.2.2.2.2.1.2 e), hdb'⟩
      have hγd := IT.add hτb hQ hq0 hdvdb hb0 hb hq hdb'
      rw [cmp_split hsa hsb, cmp_split hsa' hsb']
      have h1 := IH' (by omega) hp hq
      have h2 := IH' (by omega) hq hp
      have h3 := eq_iff_of_lt_iff h1 h2
      have h4 := IH' (by omega) ha hb
      have h5 := IH' (by omega) ha hγd
      have h6 := IH' (by omega) hb hβd
      refine or_congr (and_congr h3 h4) (or_congr (and_congr h1 h5) (and_congr h2 ?_))
      rw [← not_lt, ← not_lt]
      exact not_congr h6
    | @theta n₂ l ζ ζ' hζd hζ =>
      rw [(lt_split_iff (thetaLim_principal L (l + 1) ζ) hsa ha0).2,
        (lt_split_iff (thetaLim_principal Lα l ζ') hsa' ha'0).2]
      exact IH' (by omega) ha (IT.theta hζd hζ)
  | @theta n₁ k ξ ξ' hξd hξ =>
    have hξ'd := hξ.dom L Lα hα hξd
    cases hγ with
    | par hy => exact absurd hγα (not_le.2 hy)
    | @add n₂ m₂ b q b' q' hτb hQ hq0 hdvdb hb0 hb hq hdb' =>
      have hqf := hq.facts L Lα hα
      have hsb : IsLastSplit b q (b + q) := ⟨rfl, hQ, hq0, hdvdb⟩
      have hsb' : IsLastSplit b' q' (b' + q') :=
        ⟨rfl, hqf.2.2.2.2.2.2.1 hQ, fun e => hq0 (hqf.2.2.2.2.2.1.2 e), hdb'⟩
      have hb'0 : b' ≠ 0 := fun e => hb0 ((hb.facts L Lα hα).2.2.2.2.2.1.2 e)
      rw [(lt_split_iff (thetaLim_principal L (k + 1) ξ) hsb hb0).1,
        (lt_split_iff (thetaLim_principal Lα k ξ') hsb' hb'0).1, ← not_lt, ← not_lt]
      exact not_congr (IH' (by omega) hb (IT.theta hξd hξ))
    | @theta n₂ l ζ ζ' hζd hζ =>
      have hζ'd := hζ.dom L Lα hα hζd
      rcases lt_trichotomy k l with hkl | rfl | hkl
      · exact iff_of_true
          ((thetaLim_lt (k := k + 1) L hξd).trans_le ((L.strictMono.monotone
            (show k + 1 + 1 ≤ l + 1 by omega)).trans (Omega_le_thetaLim L (l + 1) ζ)))
          ((thetaLim_lt Lα hξ'd).trans_le ((Lα.strictMono.monotone (show k + 1 ≤ l by omega)).trans
            (Omega_le_thetaLim Lα l ζ')))
      · have hξT := ((lt_thetaLimSup_iff_TLim (k := k + 1) L).1 hξd).1
        have hζT := ((lt_thetaLimSup_iff_TLim (k := k + 1) L).1 hζd).1
        have hξ'T := ((lt_thetaLimSup_iff_TLim Lα).1 hξ'd).1
        have hζ'T := ((lt_thetaLimSup_iff_TLim Lα).1 hζ'd).1
        rw [thetaLim_lt_thetaLim_iff (m := k + 1) L hξd hζd,
          thetaLim_lt_thetaLim_iff Lα hξ'd hζ'd]
        have e1 : ξ < ζ ↔ ξ' < ζ' := IH' (by omega) hξ hζ
        have e2 : starLim Ω (k + 1) ξ < thetaLim Ω (k + 1) ζ ↔
            starLim Ωα k ξ' < thetaLim Ωα k ζ' := by
          rw [starLim_lt_iff' (k := k + 1) L hξT (thetaLim_pos L _ ζ),
            starLim_lt_iff' Lα hξ'T (thetaLim_pos Lα k ζ')]
          constructor
          · intro H β' hβ'
            obtain ⟨i, hi, β, hbt, hβ⟩ := hξ.sub_bwd L Lα hα hβ'
            exact (IH' (by omega) hbt (IT.theta hζd hζ)).1 (H β hβ)
          · intro H β hβ
            obtain ⟨i, hi, β', hbt, hβ'⟩ := hξ.sub_fwd L Lα hα hβ
            exact (IH' (by omega) hbt (IT.theta hζd hζ)).2 (H β' hβ')
        have e3 : thetaLim Ω (k + 1) ξ ≤ starLim Ω (k + 1) ζ ↔
            thetaLim Ωα k ξ' ≤ starLim Ωα k ζ' := by
          rw [le_starLim_iff' (k := k + 1) L hζT (thetaLim_pos L _ ξ),
            le_starLim_iff' Lα hζ'T (thetaLim_pos Lα k ξ')]
          constructor
          · rintro ⟨β, hβ, hle⟩
            obtain ⟨i, hi, β', hbt, hβ'⟩ := hζ.sub_fwd L Lα hα hβ
            exact ⟨β', hβ', not_lt.1 fun h' =>
              (not_lt.2 hle) ((IH' (by omega) hbt (IT.theta hξd hξ)).2 h')⟩
          · rintro ⟨β', hβ', hle⟩
            obtain ⟨i, hi, β, hbt, hβ⟩ := hζ.sub_bwd L Lα hα hβ'
            exact ⟨β, hβ, not_lt.1 fun h' =>
              (not_lt.2 hle) ((IH' (by omega) hbt (IT.theta hξd hξ)).1 h')⟩
        rw [e1, e2, e3]
      · exact iff_of_false
          (not_lt.2 ((thetaLim_lt (k := l + 1) L hζd).le.trans ((L.strictMono.monotone
            (show l + 1 + 1 ≤ k + 1 by omega)).trans (Omega_le_thetaLim L (k + 1) ξ))))
          (not_lt.2 ((thetaLim_lt Lα hζ'd).le.trans ((Lα.strictMono.monotone
            (show l + 1 ≤ k by omega)).trans (Omega_le_thetaLim Lα k ξ'))))

/-- **Lemma 2.46(a)**, order part. -/
theorem IT.lt_iff {i j : ℕ} {β β' γ γ' : Ordinal.{0}} (hβ : IT Ω Ωα i β β')
    (hγ : IT Ω Ωα j γ γ') : β < γ ↔ β' < γ' :=
  IT.lt_iff_aux L Lα hα _ i j rfl hβ hγ

theorem IT.le_iff {i j : ℕ} {β β' γ γ' : Ordinal.{0}} (hβ : IT Ω Ωα i β β')
    (hγ : IT Ω Ωα j γ γ') : β ≤ γ ↔ β' ≤ γ' := by
  rw [← not_lt, ← not_lt, hγ.lt_iff L Lα hα hβ]

theorem IT.eq_iff {i j : ℕ} {β β' γ γ' : Ordinal.{0}} (hβ : IT Ω Ωα i β β')
    (hγ : IT Ω Ωα j γ γ') : β = γ ↔ β' = γ' :=
  eq_iff_of_lt_iff (hβ.lt_iff L Lα hα hγ) (hγ.lt_iff L Lα hα hβ)

/-- `ι_{τ,α}` is a function. -/
theorem IT.unique {i j : ℕ} {β β' β'' : Ordinal.{0}} (h1 : IT Ω Ωα i β β')
    (h2 : IT Ω Ωα j β β'') : β' = β'' := (h1.eq_iff L Lα hα h2).1 rfl

/-- `ι_{τ,α}` is injective. -/
theorem IT.inj {i j : ℕ} {β γ β' : Ordinal.{0}} (h1 : IT Ω Ωα i β β') (h2 : IT Ω Ωα j γ β') :
    β = γ := (h1.eq_iff L Lα hα h2).2 rfl

theorem iotaT_eq {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') : iotaT Ω Ωα β = β' := by
  have hex : ∃ β' n, IT Ω Ωα n β β' := ⟨β', n, h⟩
  unfold iotaT
  rw [dif_pos hex]
  obtain ⟨m, hm⟩ := Classical.choose_spec hex
  exact hm.unique L Lα hα h

theorem iotaInv_eq {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') : iotaInv Ω Ωα β' = β := by
  have hex : ∃ β n, IT Ω Ωα n β β' := ⟨β, n, h⟩
  unfold iotaInv
  rw [dif_pos hex]
  obtain ⟨m, hm⟩ := Classical.choose_spec hex
  exact hm.inj L Lα hα h

/-! #### Inversion and additivity -/

omit Lα hα in
/-- Inversion at a normal form `β = a + p` (`a ≠ 0`). -/
theorem IT.inv_split {n : ℕ} {β β' a p : Ordinal.{0}} (h : IT Ω Ωα n β β')
    (hs : IsLastSplit a p β) (ha0 : a ≠ 0) :
    ∃ n₁ n₂ a' p', IT Ω Ωα n₁ a a' ∧ IT Ω Ωα n₂ p p' ∧ β' = a' + p' ∧ p' ∣ a' := by
  cases h with
  | par hξ =>
    have h1 : a ≤ a + p := le_self_add
    have h2 : p ≤ a + p := le_add_self
    rw [← hs.1] at h1 h2
    exact ⟨0, 0, a, p, IT.par (h1.trans_lt hξ), IT.par (h2.trans_lt hξ), hs.1, hs.2.2.2⟩
  | @add n₁ n₂ a₀ p₀ a' p' hτ hP hp0 hdvd ha00 ha hp hd' =>
    obtain ⟨rfl, rfl⟩ := hs.unique ⟨rfl, hP, hp0, hdvd⟩
    exact ⟨n₁, n₂, a', p', ha, hp, rfl, hd'⟩
  | @theta n₁ k ξ ξ' hξd hξ =>
    exfalso
    have hP := thetaLim_principal L (k + 1) ξ
    rw [hs.1] at hP
    exact not_principal_add ha0 hs.2.2.1 (le_of_dvd ha0 hs.2.2.2) hP

omit Lα in
/-- Inversion at a `ϑ_{k+1}`-term: `ι(ϑ_{k+1} ξ) = ϑ^α_k(ι ξ)`. -/
theorem IT.inv_theta {n k : ℕ} {ξ β' : Ordinal.{0}} (h : IT Ω Ωα n (thetaLim Ω (k + 1) ξ) β')
    (hξd : ξ < thetaLimSup Ω (k + 2)) : ∃ m ξ', IT Ω Ωα m ξ ξ' ∧ β' = thetaLim Ωα k ξ' := by
  have hge : Ω 1 ≤ thetaLim Ω (k + 1) ξ :=
    (L.strictMono.monotone (by omega : 1 ≤ k + 1)).trans (Omega_le_thetaLim L (k + 1) ξ)
  generalize hx : thetaLim Ω (k + 1) ξ = x at h
  cases h with
  | par hlt =>
    rw [← hx] at hlt
    exact absurd (hlt.trans (hα.trans (oneInf_lt L))) (not_lt.2 hge)
  | @add n₁ n₂ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' =>
    exfalso
    have hP' := thetaLim_principal L (k + 1) ξ
    rw [hx] at hP'
    exact not_principal_add ha0 hp0 (le_of_dvd ha0 hdvd) hP'
  | @theta m k' ζ ζ' hζd hζ =>
    obtain ⟨hkk, rfl⟩ := thetaLim_inj (j := k + 1) (k := k' + 1) L hξd hζd hx
    obtain rfl : k = k' := by omega
    exact ⟨m, ζ', hζ, rfl⟩

omit L hα in
theorem IT.zero : IT Ω Ωα 0 0 0 := IT.par (Lα.pos 0)

/-- Building `ι(x + q)` for a normal form `x + q`. -/
theorem IT.mk_split {n m : ℕ} {x x' q q' : Ordinal.{0}} (hx : IT Ω Ωα n x x')
    (hq : IT Ω Ωα m q q') (hP : IsPrincipal (· + ·) q) (hq0 : q ≠ 0) (hdvd : q ∣ x) (hx0 : x ≠ 0)
    (hd' : q' ∣ x') : ∃ k, IT Ω Ωα k (x + q) (x' + q') := by
  by_cases hτ : Ωα 0 ≤ x + q
  · exact ⟨_, IT.add hτ hP hq0 hdvd hx0 hx hq hd'⟩
  · have hlt : x + q < Ωα 0 := not_le.1 hτ
    rw [(hx.facts L Lα hα).2.2.2.1 (le_self_add.trans_lt hlt),
      (hq.facts L Lα hα).2.2.2.1 (le_add_self.trans_lt hlt)]
    exact ⟨0, IT.par hlt⟩

/-- `ι(x + q) = ι x + ι q` for principal `q` in the domain. -/
theorem IT.add_principal : ∀ x : Ordinal.{0}, ∀ {x' q q' : Ordinal.{0}} {n m : ℕ},
    IT Ω Ωα n x x' → IT Ω Ωα m q q' → IsPrincipal (· + ·) q → q ≠ 0 →
      ∃ k, IT Ω Ωα k (x + q) (x' + q') := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x IH => ?_
  intro x' q q' n m hx hq hP hq0
  have hqf := hq.facts L Lα hα
  have hP' : IsPrincipal (· + ·) q' := hqf.2.2.2.2.2.2.1 hP
  have hq'0 : q' ≠ 0 := fun e => hq0 (hqf.2.2.2.2.2.1.2 e)
  have hxf := hx.facts L Lα hα
  rcases lt_or_ge x q with hlt | hge
  · have e1 : x + q = q := isPrincipal_add_iff_add_left_eq_self.1 hP x hlt
    have e2 : x' + q' = q' :=
      isPrincipal_add_iff_add_left_eq_self.1 hP' x' ((hx.lt_iff L Lα hα hq).1 hlt)
    rw [e1, e2]; exact ⟨m, hq⟩
  have hx0 : x ≠ 0 := ((pos_iff_ne_zero.2 hq0).trans_le hge).ne'
  have hx'0 : x' ≠ 0 := fun e => hx0 (hxf.2.2.2.2.2.1.2 e)
  have hge' : q' ≤ x' := (hq.le_iff L Lα hα hx).1 hge
  by_cases hxP : IsPrincipal (· + ·) x
  · exact hx.mk_split L Lα hα hq hP hq0 (principal_dvd_of_le hP hq0 hxP hx0 hge) hx0
      (principal_dvd_of_le hP' hq'0 (hxf.2.2.2.2.2.2.1 hxP) hx'0 hge')
  · have hs := lastSplit_spec hx0
    set a := (lastSplit x).1
    set p := (lastSplit x).2
    have ha0 : a ≠ 0 := fun e => by
      apply hxP; rw [hs.1, e, zero_add]; exact hs.2.1
    obtain ⟨n₁, n₂, a', p', ha, hp, e, hd'⟩ := hx.inv_split L hs ha0
    have hpf := hp.facts L Lα hα
    have hpP' : IsPrincipal (· + ·) p' := hpf.2.2.2.2.2.2.1 hs.2.1
    have hp'0 : p' ≠ 0 := fun e => hs.2.2.1 (hpf.2.2.2.2.2.1.2 e)
    rcases lt_or_ge p q with hpq | hpq
    · obtain ⟨k, hk⟩ := IH a hs.lt ha hq hP hq0
      have e1 : x + q = a + q := by
        rw [hs.1, add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hP p hpq]
      have e2 : x' + q' = a' + q' := by
        rw [e, add_assoc,
          isPrincipal_add_iff_add_left_eq_self.1 hP' p' ((hp.lt_iff L Lα hα hq).1 hpq)]
      rw [e1, e2]; exact ⟨k, hk⟩
    · have hqp : q ∣ p := principal_dvd_of_le hP hq0 hs.2.1 hs.2.2.1 hpq
      have hq'p' : q' ∣ p' :=
        principal_dvd_of_le hP' hq'0 hpP' hp'0 ((hq.le_iff L Lα hα hp).1 hpq)
      refine hx.mk_split L Lα hα hq hP hq0 ?_ hx0 ?_
      · rw [hs.1]; exact dvd_add' (hqp.trans hs.2.2.2) hqp
      · rw [e]; exact dvd_add' (hq'p'.trans hd') hq'p'

/-- **Lemma 2.46(a)**, `+` part: the domain of `ι` is closed under `+` and `ι` is additive. -/
theorem IT.add_dom : ∀ y : Ordinal.{0}, ∀ {x x' y' : Ordinal.{0}} {n m : ℕ},
    IT Ω Ωα n x x' → IT Ω Ωα m y y' → ∃ k, IT Ω Ωα k (x + y) (x' + y') := by
  intro y
  induction y using WellFoundedLT.induction with
  | _ y IH => ?_
  intro x x' y' n m hx hy
  have hyf := hy.facts L Lα hα
  by_cases hy0 : y = 0
  · have hy'0 : y' = 0 := hyf.2.2.2.2.2.1.1 hy0
    rw [hy0, hy'0, add_zero, add_zero]; exact ⟨n, hx⟩
  by_cases hyP : IsPrincipal (· + ·) y
  · exact IT.add_principal L Lα hα x hx hy hyP hy0
  · have hs := lastSplit_spec hy0
    set b := (lastSplit y).1
    set q := (lastSplit y).2
    have hb0 : b ≠ 0 := fun e => by
      apply hyP; rw [hs.1, e, zero_add]; exact hs.2.1
    obtain ⟨n₁, n₂, b', q', hb, hq, e, -⟩ := hy.inv_split L hs hb0
    obtain ⟨k, hk⟩ := IH b hs.lt hx hb
    obtain ⟨k', hk'⟩ := IT.add_principal L Lα hα (x + b) hk hq hs.2.1 hs.2.2.1
    rw [hs.1, e, ← add_assoc, ← add_assoc]
    exact ⟨k', hk'⟩

/-- Reconstruction: if every normal-form summand of `x` is in the domain, so is `x`. -/
theorem IT.recon : ∀ x : Ordinal.{0}, (∀ e, Summand e x → ∃ n x', IT Ω Ωα n (ω ^ e) x') →
    ∃ n x', IT Ω Ωα n x x' := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x IH => ?_
  intro hS
  by_cases hx0 : x = 0
  · exact ⟨0, 0, by rw [hx0]; exact IT.zero Lα⟩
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
    obtain ⟨k, hk⟩ := IT.add_principal L Lα hα _ ha hp hs.2.1 hs.2.2.1
    rw [hs.1]
    exact ⟨k, _, hk⟩

/-! #### The domain is `Tτ↾α`, the range is `Tα` -/

/-- **Lemma 2.46(a)**: the domain of `ι_{τ,α}` lies in `Tτ↾α`. -/
theorem IT.tsub {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') : TRestr Ω (Ωα 0) β := by
  have hα1 : Ωα 0 < Ω 1 := hα.trans (oneInf_lt L)
  refine ⟨(h.facts L Lα hα).1, ?_⟩
  induction h with
  | @par ξ hξ =>
    have hT := ((IT.par (Ω := Ω) hξ).facts L Lα hα).1
    exact (starLim_le_self (m := 0) L (TLim_mono L hT 1 (Nat.zero_le 1))
      (hξ.trans hα1)).trans_lt hξ
  | @add n m a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    have haT := (ha.facts L Lα hα).1
    have hpT := (hp.facts L Lα hα).1
    exact (starLim_add_le (m := 0) L (TLim_mono L haT 1 (Nat.zero_le 1))
      (TLim_mono L hpT 1 (Nat.zero_le 1))).trans_lt (max_lt iha ihp)
  | @theta n k ξ ξ' hξd hξ ih =>
    have hξT := (hξ.facts L Lα hα).1
    have hθT := ((IT.theta hξd hξ).facts L Lα hα).1
    refine (starLim_mono (m := 0) L (TLim_mono L hθT 1 (Nat.zero_le 1))
      (TLim_mono L hξT 1 (Nat.zero_le 1)) fun γ hγ => ?_).trans_lt ih
    rcases Sub.app_cases (k := k + 1) L hγ.1 hξd with e | ⟨-, hs⟩
    · exfalso
      rw [e] at hγ
      exact absurd hγ.2.2.2 (not_lt.2 ((L.strictMono.monotone (by omega : 1 ≤ k + 1)).trans
        (Omega_le_thetaLim L (k + 1) ξ)))
    · exact ⟨hs, hγ.2⟩

theorem IT.total_summand (hτα : Ω 0 ≤ Ωα 0) {β : Ordinal.{0}} (hT : TLim Ω 0 β) :
    ∀ e, Summand e β → starLim Ω 0 (ω ^ e) < Ωα 0 → ∃ n x', IT Ω Ωα n (ω ^ e) x' := by
  induction hT with
  | @lowΩ ξ hξ =>
    intro e he _
    exact ⟨0, _, IT.par (((summand_le he).trans_lt hξ).trans_le hτα)⟩
  | add _ _ ih₁ ih₂ =>
    intro e he hst
    rcases summand_add he with h | h
    · exact ih₁ e h hst
    · exact ih₂ e h hst
  | @high k ζ _ hζ hζT ih =>
    intro e he hst
    have he' := summand_principal (thetaLim_principal L k ζ) he
    rw [he'] at hst ⊢
    have hζd : ζ < thetaLimSup Ω (k + 1) :=
      (lt_thetaLimSup_iff_TLim L).2 ⟨TLim_mono L hζT (k + 1) (Nat.zero_le _), hζ⟩
    cases k with
    | zero =>
      rw [starLim_thetaLim (m := 0) L hζd] at hst
      exact ⟨0, _, IT.par hst⟩
    | succ k =>
      have hζT1 : TLim Ω 1 ζ := TLim_mono L hζT 1 (Nat.zero_le 1)
      have hθT1 : TLim Ω 1 (thetaLim Ω (k + 1) ζ) :=
        TLim_mono L (TLim.high (Nat.zero_le _) hζ hζT) 1 (Nat.zero_le 1)
      have hle : starLim Ω 0 ζ ≤ starLim Ω 0 (thetaLim Ω (k + 1) ζ) :=
        starLim_mono (m := 0) L hζT1 hθT1 fun γ hγ => ⟨Sub.app (by omega) hζd hγ.1, hγ.2⟩
      obtain ⟨n, ζ', hζ'⟩ := IT.recon L Lα hα ζ fun e'' he'' => ih e'' he''
        ((starLim_le_of_summands (m := 0) L hζT1 fun f hf => by
          rw [eq_of_summand_opow hf]; exact he'').trans_lt (hle.trans_lt hst))
      exact ⟨_, _, IT.theta hζd hζ'⟩

/-- **Lemma 2.46(a)**: every element of `Tτ↾α` is in the domain of `ι_{τ,α}` (for `τ ≤ α`). -/
theorem IT.total (hτα : Ω 0 ≤ Ωα 0) {β : Ordinal.{0}} (h : TRestr Ω (Ωα 0) β) :
    ∃ n β', IT Ω Ωα n β β' :=
  IT.recon L Lα hα β fun e he => IT.total_summand L Lα hα hτα h.1 e he
    ((starLim_le_of_summands (m := 0) L (TLim_mono L h.1 1 (Nat.zero_le 1)) fun f hf => by
      rw [eq_of_summand_opow hf]; exact he).trans_lt h.2)

/-- **Lemma 2.46(a)**: every element of `Tα` is an `ι_{τ,α}`-image. -/
theorem IT.surj {β' : Ordinal.{0}} (h : TLim Ωα 0 β') : ∃ n β, IT Ω Ωα n β β' := by
  induction h with
  | lowΩ hx => exact ⟨0, _, IT.par hx⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨n₁, x, hx⟩ := ih₁
    obtain ⟨n₂, y, hy⟩ := ih₂
    obtain ⟨k, hk⟩ := IT.add_dom L Lα hα _ hx hy
    exact ⟨k, _, hk⟩
  | @high k ξ' _ hξ' _ ih =>
    obtain ⟨n, ξ, hξ⟩ := ih
    have hf := hξ.facts L Lα hα
    have hξ3 : ξ < Ω (k + 1 + 2) := (hf.2.2.1 (k + 2)).2 hξ'
    exact ⟨_, _, IT.theta (TLim_dom L hf.1 (Nat.zero_le (k + 1)) hξ3) hξ⟩

/-- Footnote 1 of Def 2.45: below `Ω₁`, `Tτ↾α` is exactly `α` (no `ϑτ`-term `≥ α`). -/
theorem TRestr_iff_lt (hτα : Ω 0 ≤ Ωα 0) {β : Ordinal.{0}} (hβ : β < Ω 1) :
    TRestr Ω (Ωα 0) β ↔ β < Ωα 0 := by
  constructor
  · intro h
    obtain ⟨n, β', h'⟩ := IT.total L Lα hα hτα h
    exact (h'.facts L Lα hα).2.2.2.2.1 hβ
  · intro h
    exact (IT.par (Ω := Ω) h).tsub L Lα hα

theorem iotaInv_iotaT (hτα : Ω 0 ≤ Ωα 0) {β : Ordinal.{0}} (h : TRestr Ω (Ωα 0) β) :
    iotaInv Ω Ωα (iotaT Ω Ωα β) = β := by
  obtain ⟨n, β', h'⟩ := IT.total L Lα hα hτα h
  rw [iotaT_eq L Lα hα h', iotaInv_eq L Lα hα h']

theorem iotaT_iotaInv {β' : Ordinal.{0}} (h : TLim Ωα 0 β') :
    iotaT Ω Ωα (iotaInv Ω Ωα β') = β' := by
  obtain ⟨n, β, h'⟩ := IT.surj L Lα hα h
  rw [iotaInv_eq L Lα hα h', iotaT_eq L Lα hα h']

/-- **Lemma 2.46(a)**, packaged: `ι_{τ,α}` is an order isomorphism from `Tτ↾α` onto `Tα` that is
additive (for `τ ≤ α ∈ Tτ ∩ Ω₁`, any ladder `Ωα` over `α`). -/
theorem IT.iso (hτα : Ω 0 ≤ Ωα 0) :
    (∀ β, TRestr Ω (Ωα 0) β ↔ ∃ n β', IT Ω Ωα n β β') ∧
    (∀ β', TLim Ωα 0 β' ↔ ∃ n β, IT Ω Ωα n β β') ∧
    (∀ {i j β β' γ γ'}, IT Ω Ωα i β β' → IT Ω Ωα j γ γ' →
      (β < γ ↔ β' < γ') ∧ ∃ k, IT Ω Ωα k (β + γ) (β' + γ')) :=
  ⟨fun _ => ⟨IT.total L Lα hα hτα, fun ⟨_, _, h⟩ => h.tsub L Lα hα⟩,
   fun _ => ⟨IT.surj L Lα hα, fun ⟨_, _, h⟩ => (h.facts L Lα hα).2.1⟩,
   fun hβ hγ => ⟨hβ.lt_iff L Lα hα hγ, IT.add_dom L Lα hα _ hβ hγ⟩⟩

theorem iotaT_lt_iff (hτα : Ω 0 ≤ Ωα 0) {β γ : Ordinal.{0}} (hβ : TRestr Ω (Ωα 0) β)
    (hγ : TRestr Ω (Ωα 0) γ) : iotaT Ω Ωα β < iotaT Ω Ωα γ ↔ β < γ := by
  obtain ⟨n, β', h1⟩ := IT.total L Lα hα hτα hβ
  obtain ⟨m, γ', h2⟩ := IT.total L Lα hα hτα hγ
  rw [iotaT_eq L Lα hα h1, iotaT_eq L Lα hα h2]
  exact (h1.lt_iff L Lα hα h2).symm

theorem iotaT_add (hτα : Ω 0 ≤ Ωα 0) {β γ : Ordinal.{0}} (hβ : TRestr Ω (Ωα 0) β)
    (hγ : TRestr Ω (Ωα 0) γ) : iotaT Ω Ωα (β + γ) = iotaT Ω Ωα β + iotaT Ω Ωα γ := by
  obtain ⟨n, β', h1⟩ := IT.total L Lα hα hτα hβ
  obtain ⟨m, γ', h2⟩ := IT.total L Lα hα hτα hγ
  obtain ⟨k, hk⟩ := IT.add_dom L Lα hα _ h1 h2
  rw [iotaT_eq L Lα hα hk, iotaT_eq L Lα hα h1, iotaT_eq L Lα hα h2]

/-- `ι(ϑ_{k+1} ξ) = ϑ^α_k(ι ξ)`. -/
theorem iotaT_theta {n k : ℕ} {ξ ξ' : Ordinal.{0}} (h : IT Ω Ωα n ξ ξ')
    (hξd : ξ < thetaLimSup Ω (k + 2)) :
    iotaT Ω Ωα (thetaLim Ω (k + 1) ξ) = thetaLim Ωα k (iotaT Ω Ωα ξ) := by
  rw [iotaT_eq L Lα hα (IT.theta hξd h), iotaT_eq L Lα hα h]

end Iota

/-! ### Lemma 2.47: `ι_{τ,γ} = π_{γ,α} ∘ ι_{τ,α}` on `Tτ↾γ` -/

section L247

variable {Ω Ωγ Ωα : ℕ → Ordinal.{0}} (L : Ladder Ω) (Lγ : Ladder Ωγ) (Lα : Ladder Ωα)
  (hα : Ωα 0 < oneInf Ω) (hγα : Ωγ 0 < Ωα 0)
include L Lγ Lα hα hγα

/-- **Lemma 2.47** (= 7.8 of [55]), relational form: if `ι_{τ,γ}(β) = β'` then
`ι_{τ,α}(β) = β''` with `π_{γ,α}(β'') = β'`. -/
theorem lemma_2_47_rel {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωγ n β β') :
    ∃ m β'' k, IT Ω Ωα m β β'' ∧ BT Ωα Ωγ k β'' β' := by
  induction h with
  | @par ξ hξ => exact ⟨0, ξ, 0, IT.par (hξ.trans hγα), BT.par (hξ.trans hγα) hξ⟩
  | @add n₁ m₁ a p a' p' hτ hP hp0 hdvd ha0 ha hp hd' iha ihp =>
    obtain ⟨i₁, a'', k₁, ha1, hb1⟩ := iha
    obtain ⟨i₂, p'', k₂, hp1, hb2⟩ := ihp
    obtain ⟨k, hk⟩ := IT.add_dom L Lα hα _ ha1 hp1
    obtain ⟨k', hk'⟩ := BT.add_dom Lα Lγ _ hb1 hb2
    exact ⟨k, _, k', hk, hk'⟩
  | @theta n₁ k ξ ξ' hξd hξ ih =>
    obtain ⟨m, ξ'', k₁, h1, h2⟩ := ih
    exact ⟨_, _, _, IT.theta hξd h1, BT.theta (h1.dom L Lα hα hξd) h2⟩

/-- **Lemma 2.47** (= 7.8 of [55]): for `τ ≤ γ < α` in `Tτ ∩ Ω₁` and `β ∈ Tτ↾γ`,
`ι_{τ,γ}(β) = π_{γ,α}(ι_{τ,α}(β))`. -/
theorem lemma_2_47 (hγ : Ωγ 0 < oneInf Ω) (hτγ : Ω 0 ≤ Ωγ 0) {β : Ordinal.{0}}
    (hβ : TRestr Ω (Ωγ 0) β) : baseT Ωα Ωγ (iotaT Ω Ωα β) = iotaT Ω Ωγ β := by
  obtain ⟨n, β', h⟩ := IT.total L Lγ hγ hτγ hβ
  obtain ⟨m, β'', k, h1, h2⟩ := lemma_2_47_rel L Lγ Lα hα hγα h
  rw [iotaT_eq L Lα hα h1, iotaT_eq L Lγ hγ h, baseT_eq Lα Lγ h2]

/-- **Lemma 2.47**, last claim: the image of `ι_{τ,α}↾Tτ↾γ` is `Tα[γ]`. -/
theorem lemma_2_47_image (hγ : Ωγ 0 < oneInf Ω) (hτγ : Ω 0 ≤ Ωγ 0) (x : Ordinal.{0}) :
    TSub Ωα (Ωγ 0) x ↔ ∃ n β, TRestr Ω (Ωγ 0) β ∧ IT Ω Ωα n β x := by
  constructor
  · intro hx
    obtain ⟨k, x', hb⟩ := BT.total Lα Lγ hx
    obtain ⟨n, β, hγit⟩ := IT.surj L Lγ hγ (hb.facts Lα Lγ).2.1
    obtain ⟨m, y, k', h1, h2⟩ := lemma_2_47_rel L Lγ Lα hα hγα hγit
    have e : y = x := h2.inj Lα Lγ hb
    exact ⟨m, β, hγit.tsub L Lγ hγ, e ▸ h1⟩
  · rintro ⟨n, β, hβ, h⟩
    obtain ⟨m, β', hγit⟩ := IT.total L Lγ hγ hτγ hβ
    obtain ⟨m', y, k, h1, h2⟩ := lemma_2_47_rel L Lγ Lα hα hγα hγit
    have e : y = x := h1.unique L Lα hα h
    rw [← e]
    exact h2.tsub Lα

end L247

/-! ### `α⁺` and `λ^τ_α` (Lemma 2.48) -/

section Lambda

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

/-- `α < α⁺`, and `Δ + η + 1` is in the domain of `ϑτ`. -/
theorem lt_alphaPlus {α : Ordinal.{0}} (hαT : IsTheta0 Ω α) :
    α < alphaPlus Ω α ∧ arg0 Ω α + 1 < thetaLimSup Ω 1 := by
  obtain ⟨hd, -, he⟩ := hαT.spec L
  have hΔ : Ω 1 ∣ argD Ω α := lvl_dvd 0 _
  have hη : argE Ω α < Ω 1 := mod_lt _ (L.pos 1).ne'
  have hd1 := (dom0_iff L).1 hd
  have hΔT : TLim Ω 1 (argD Ω α) :=
    TLim_one_lvl L hΔ hη (by rw [argD_add_argE]; exact hd1.1)
  have hη1 : argE Ω α + 1 < Ω 1 := L.add_one_lt hη
  have e1 : argD Ω α + (argE Ω α + 1) = arg0 Ω α + 1 := by rw [← add_assoc, argD_add_argE]
  have h2 : argD Ω α + (argE Ω α + 1) < Ω 2 := by rw [e1]; exact L.add_one_lt (m := 1) hd1.2
  have hd' : argD Ω α + (argE Ω α + 1) < thetaLimSup Ω 1 := dom_add L hΔT hη1 h2
  have key := thetaLim_add_lt L hΔ (Order.lt_add_one_iff.2 le_rfl) hη1 hd'
  rw [argD_add_argE, he, e1] at key
  rw [e1] at hd'
  exact ⟨key, hd'⟩

omit L in
theorem logend_le_self (η : Ordinal.{0}) : logend η ≤ η := by
  by_cases h : η = 0
  · unfold logend; rw [if_pos h]; exact zero_le
  · unfold logend; rw [if_neg h]
    exact (log_le_self ω _).trans (lastSplit_snd_le_self η)

omit L in
theorem zetaDeg_le_argE (α : Ordinal.{0}) : zetaDeg Ω α ≤ argE Ω α := by
  unfold zetaDeg
  split_ifs
  · exact zero_le
  · exact logend_le_self _

/-- `η < α` for `α = ϑτ(Δ + η)`. -/
theorem argE_lt_self {α : Ordinal.{0}} (hαT : IsTheta0 Ω α) : argE Ω α < α := by
  obtain ⟨hd, -, he⟩ := hαT.spec L
  have := mod_lt_thetaLim0 L hd
  rwa [he] at this

/-- `Δ ∈ Tτ↾α` for `α = ϑτ(Δ + η)` (Lemma 2.26: `(Δ + η)* < α`). -/
theorem argD_mem_TRestr {α : Ordinal.{0}} (hαT : IsTheta0 Ω α) : TRestr Ω α (argD Ω α) := by
  obtain ⟨hd, hT, he⟩ := hαT.spec L
  have hΔ : Ω 1 ∣ argD Ω α := lvl_dvd 0 _
  have hη : argE Ω α < Ω 1 := mod_lt _ (L.pos 1).ne'
  refine ⟨TLim_zero_lvl L hΔ hη (by rw [argD_add_argE]; exact hT), ?_⟩
  have h1 := starLim_lvl_le L ((dom0_iff L).1 hd).1
  have h2 := starLim_lt_thetaLim (m := 0) L hd
  rw [he] at h2
  exact h1.trans_lt h2

omit L in
theorem lambdaOp_of_eps {Ωα : ℕ → Ordinal.{0}} {α : Ordinal.{0}} (h : argD Ω α ≠ 0) :
    lambdaOp Ω Ωα α = iotaT Ω Ωα (argD Ω α) + zetaDeg Ω α := by
  unfold lambdaOp; rw [if_pos h]

omit L in
theorem lambdaOp_of_not_eps {Ωα : ℕ → Ordinal.{0}} {α : Ordinal.{0}} (h : argD Ω α = 0) :
    lambdaOp Ω Ωα α = zetaDeg Ω α := by
  unfold lambdaOp; rw [if_neg (not_not.2 h)]

/-- `α ∈ E` for `α = ϑτ(Δ + η)` with `Δ ≠ 0` (Lemma 2.29). -/
theorem eps_of_argD_ne_zero {α : Ordinal.{0}} (hαT : IsTheta0 Ω α) (h : argD Ω α ≠ 0) :
    ω ^ α = α ∧ Ω 0 < α := by
  obtain ⟨hd, -, he⟩ := hαT.spec L
  rw [← argD_add_argE α] at hd he
  have := (thetaLim_epsilon_iff_Delta (m := 0) (Δ := argD Ω α) (η := argE Ω α) L (lvl_dvd 0 _)
    (mod_lt _ (L.pos 1).ne') hd).2 (pos_iff_ne_zero.2 h)
  rwa [he] at this

/-- `ι_{τ,α}(Δ) ∈ [α, Ωα₁)` for `α = ϑτ(Δ + η) ∈ E`. -/
theorem iotaT_argD_bounds {Ωα : ℕ → Ordinal.{0}} (Lα : Ladder Ωα) {α : Ordinal.{0}}
    (hΩα : Ωα 0 = α) (hαT : IsTheta0 Ω α) (hτα : Ω 0 < α) (h : argD Ω α ≠ 0) :
    α ≤ iotaT Ω Ωα (argD Ω α) ∧ iotaT Ω Ωα (argD Ω α) < Ωα 1 := by
  subst hΩα
  have hα : Ωα 0 < oneInf Ω := (TLim_zero_iff_lt_oneInf L hαT.2.2.2).1 hαT.1
  obtain ⟨n, Δ', hIT⟩ := IT.total L Lα hα hτα.le (argD_mem_TRestr L hαT)
  rw [iotaT_eq L Lα hα hIT]
  obtain ⟨hd, -, -⟩ := hαT.spec L
  have hΩ1 : Ω 1 ≤ argD Ω (Ωα 0) := Ordinal.le_of_dvd h (lvl_dvd 0 _)
  have hlt2 : argD Ω (Ωα 0) < Ω 2 :=
    (lvl_mono (Ω := Ω) (m := 0) (le_refl _)).trans_lt
      ((Ordinal.mul_div_le (arg0 Ω (Ωα 0)) (Ω 1)).trans_lt ((dom0_iff L).1 hd).2)
  have hf := hIT.facts L Lα hα
  exact ⟨(hIT.ge_alpha L Lα hα ((hα.trans (oneInf_lt L)).le.trans hΩ1)).2, (hf.2.2.1 1).1 hlt2⟩

private theorem expoT_limit_iff (hτE : ω ^ Ω 0 = Ω 0) {η : Ordinal.{0}} (hη1 : η < Ω 1)
    (hT : TLim Ω 0 η) (hη0 : η ≠ 0) :
    Order.IsSuccLimit (expoT (Ω 0) η) ↔
      ¬ (IsSupPt Ω 0 η ∨ η = 0 ∨ (lastSplit η).2 = 1) := by
  by_cases ht : EpsTail (Ω 0) η
  · rw [expoT_of_tail (by rw [hτE]; exact ht)]
    refine iff_of_false (Order.not_isSuccLimit_add_one η) (not_not.2 ?_)
    obtain ⟨δ, m, hδ, hτδ, hηe⟩ := ht
    cases m with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hηe
      subst hηe
      exact Or.inl (isSupPt_zero_of_eps L hτE hδ hτδ hη1)
    | succ m =>
      right; right
      rw [hηe, Nat.cast_succ, ← add_assoc, lastSplit_eq
        (⟨rfl, principal_one, one_ne_zero, one_dvd _⟩ : IsLastSplit (δ + m) 1 (δ + m + 1))]
  · rw [expoT_of_not_tail (by rw [hτE]; exact ht), Ordinal.isSuccLimit_add_iff]
    have hns := not_isSupPt_zero_of_not_epsTail L hτE hη1 hT hη0 ht
    have e1 : (Order.IsSuccLimit η ∨ η = 0 ∧ Order.IsSuccLimit (Ω 0)) ↔ Order.IsSuccLimit η :=
      ⟨fun h => h.resolve_right fun h' => hη0 h'.1, Or.inl⟩
    have e2 : ¬ (IsSupPt Ω 0 η ∨ η = 0 ∨ (lastSplit η).2 = 1) ↔ ¬ (lastSplit η).2 = 1 := by
      constructor
      · exact fun h h' => h (Or.inr (Or.inr h'))
      · rintro h (h' | h' | h')
        exacts [hns h', hη0 h', h h']
    rw [e1, e2]
    obtain ⟨a, p, hsp⟩ : ∃ a p, IsLastSplit a p η := ⟨_, _, lastSplit_spec hη0⟩
    rw [lastSplit_eq hsp, hsp.1]
    show Order.IsSuccLimit (a + p) ↔ ¬ p = 1
    obtain ⟨c, rfl⟩ := principal_eq_opow hsp.2.1 hsp.2.2.1
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [opow_zero]
      exact iff_of_false (Order.not_isSuccLimit_add_one a) (not_not.2 rfl)
    · have h1 : 1 < ω ^ c :=
        one_lt_omega0.trans_le (left_le_opow ω (pos_iff_ne_zero.2 hc0))
      exact iff_of_true (Ordinal.isSuccLimit_add a
        (isSuccLimit_of_isPrincipal_add h1 (isPrincipal_add_omega0_opow c))) h1.ne'

/-- **Lemma 2.48(a)** (= 7.6 of [55]): for `τ ∈ E` and `α = ϑτ(Δ + η) ∈ Tτ`, `α > τ`:
`λ^τ_α = 0` iff `α ∉ L` (`α` is not a limit of additive principal numbers). -/
theorem lambdaOp_eq_zero_iff {Ωα : ℕ → Ordinal.{0}} (Lα : Ladder Ωα) {α : Ordinal.{0}}
    (hΩα : Ωα 0 = α) (hτE : ω ^ Ω 0 = Ω 0) (hαT : IsTheta0 Ω α) (hτα : Ω 0 < α) :
    lambdaOp Ω Ωα α = 0 ↔ ¬ IsLimP α := by
  obtain ⟨hd, hT, he⟩ := hαT.spec L
  have hΔ : Ω 1 ∣ argD Ω α := lvl_dvd 0 _
  have hη : argE Ω α < Ω 1 := mod_lt _ (L.pos 1).ne'
  by_cases hΔ0 : argD Ω α = 0
  · rw [lambdaOp_of_not_eps hΔ0, zetaDeg_eq_zero_iff, hΔ0]
    have heα : thetaLim Ω 0 (argE Ω α) = α := by
      have := he
      rw [← argD_add_argE α, hΔ0, zero_add] at this
      exact this
    have hexp : α = ω ^ expoT (Ω 0) (argE Ω α) := by
      conv_lhs => rw [← heα]
      rw [thetaLim_zero_eq_opow L _ hη, log_omega0_of_opow_self hτE]
    have hη0 : argE Ω α ≠ 0 := by
      intro h0
      rw [h0, thetaLim_zero L] at heα
      exact hτα.ne heα
    have hηT : TLim Ω 0 (argE Ω α) :=
      TLim_zero_mod L hΔ hη (by rw [argD_add_argE]; exact hT)
    have hiff : IsLimP α ↔ Order.IsSuccLimit (expoT (Ω 0) (argE Ω α)) := by
      constructor
      · rintro ⟨e, he', hl⟩
        have h3 : ω ^ e = ω ^ expoT (Ω 0) (argE Ω α) := he'.symm.trans hexp
        have h4 : e = expoT (Ω 0) (argE Ω α) := le_antisymm
          ((opow_le_opow_iff_right one_lt_omega0).1 h3.le)
          ((opow_le_opow_iff_right one_lt_omega0).1 h3.ge)
        rw [← h4]
        exact hl
      · intro hl
        exact ⟨_, hexp, hl⟩
    rw [hiff, expoT_limit_iff L hτE hη hηT hη0, Classical.not_not]
  · rw [lambdaOp_of_eps hΔ0]
    subst hΩα
    have hα : Ωα 0 < oneInf Ω := (TLim_zero_iff_lt_oneInf L hαT.2.2.2).1 hαT.1
    obtain ⟨n, Δ', hIT⟩ := IT.total L Lα hα hτα.le (argD_mem_TRestr L hαT)
    rw [iotaT_eq L Lα hα hIT]
    have hΔ'0 : Δ' ≠ 0 := fun e => hΔ0 ((hIT.facts L Lα hα).2.2.2.2.2.1.2 e)
    have hsum : Δ' + zetaDeg Ω (Ωα 0) ≠ 0 :=
      fun e => hΔ'0 (le_antisymm (le_self_add.trans_eq e) zero_le)
    have heps := eps_of_argD_ne_zero L hαT hΔ0
    have hL : IsLimP (Ωα 0) := ⟨Ωα 0, heps.1.symm,
      isSuccLimit_of_isPrincipal_add ((one_lt_of_opow_self hτE).trans hτα) hαT.2.1⟩
    exact iff_of_false hsum fun h' => h' hL

/-- **Lemma 2.48(b)** (= 7.7 of [55]), reduced to Lemma 2.46(a)'s bound: `λ^τ_α < α⁺` whenever
`ι_{τ,α}(Δ) < α⁺` in case `Δ ≠ 0`. -/
theorem lambdaOp_lt_alphaPlus {Ωα : ℕ → Ordinal.{0}} {α : Ordinal.{0}} (hαT : IsTheta0 Ω α)
    (hι : argD Ω α ≠ 0 → iotaT Ω Ωα (argD Ω α) < alphaPlus Ω α) :
    lambdaOp Ω Ωα α < alphaPlus Ω α := by
  have hz : zetaDeg Ω α < alphaPlus Ω α :=
    (zetaDeg_le_argE α).trans_lt ((argE_lt_self L hαT).trans (lt_alphaPlus L hαT).1)
  by_cases hΔ0 : argD Ω α = 0
  · rw [lambdaOp_of_not_eps hΔ0]; exact hz
  · rw [lambdaOp_of_eps hΔ0]; exact thetaLim_principal L 0 _ (hι hΔ0) hz

/-- **Lemma 2.48(b)** for `α ∉ E`: `λ^τ_α = ζ^τ_α ≤ η < α < α⁺`, unconditionally. -/
theorem lambdaOp_lt_alphaPlus_of_not_eps {Ωα : ℕ → Ordinal.{0}} {α : Ordinal.{0}}
    (hαT : IsTheta0 Ω α) (hΔ0 : argD Ω α = 0) : lambdaOp Ω Ωα α < alphaPlus Ω α :=
  lambdaOp_lt_alphaPlus L hαT fun h => absurd hΔ0 h

end Lambda

/-- **Lemma 2.48(e)** (= 7.10 of [55]) for `α ∉ E`: for `τ, σ ∈ E` and `α ∈ Tτ[σ] ∩ (τ, τ^∞) ∩ P`
with `Δ = 0`, `λ^τ_α ∈ Tτ[σ]` and `π_{σ,τ}(λ^τ_α) = λ^σ_{π α}` (any ladders `Ωα`, `Ωα'`). -/
theorem lambdaOp_base_comm {Ω Ω' Ωα Ωα' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')
    (hτE : ω ^ Ω 0 = Ω 0) (hσE : ω ^ Ω' 0 = Ω' 0) {n : ℕ} {α α' : Ordinal.{0}}
    (h : BT Ω Ω' n α α') (hαT : IsTheta0 Ω α) (hΔ0 : argD Ω α = 0) :
    argD Ω' α' = 0 ∧ TSub Ω (Ω' 0) (lambdaOp Ω Ωα α) ∧
      ∃ k, BT Ω Ω' k (lambdaOp Ω Ωα α) (lambdaOp Ω' Ωα' α') := by
  obtain ⟨kD, hD⟩ := h.argD_comm L L' hαT
  have hΔ0' : argD Ω' α' = 0 := (hD.facts L L').2.2.2.2.1.1 hΔ0
  rw [lambdaOp_of_not_eps hΔ0, lambdaOp_of_not_eps hΔ0']
  exact ⟨hΔ0', h.zetaDeg_mem L L' hτE hσE hαT, h.zetaDeg_comm L L' hτE hσE hαT⟩

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.IT.facts
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.dom
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.window
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.ge_alpha
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.sub_fwd
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.sub_bwd
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.lt_iff_aux
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.lt_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.le_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.eq_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.unique
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.inj
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaInv_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.inv_split
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.inv_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.zero
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.mk_split
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.add_principal
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.add_dom
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.recon
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.tsub
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.total_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.total
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.surj
#print axioms LogicUnity.CrossRepo.Wilken2021.TRestr_iff_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaInv_iotaT
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_iotaInv
#print axioms LogicUnity.CrossRepo.Wilken2021.IT.iso
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_lt_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_add
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_theta
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_47_rel
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_47
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_47_image
#print axioms LogicUnity.CrossRepo.Wilken2021.lt_alphaPlus
#print axioms LogicUnity.CrossRepo.Wilken2021.logend_le_self
#print axioms LogicUnity.CrossRepo.Wilken2021.zetaDeg_le_argE
#print axioms LogicUnity.CrossRepo.Wilken2021.argE_lt_self
#print axioms LogicUnity.CrossRepo.Wilken2021.argD_mem_TRestr
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_of_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_of_not_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.eps_of_argD_ne_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.iotaT_argD_bounds
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_eq_zero_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_lt_alphaPlus
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_lt_alphaPlus_of_not_eps
#print axioms LogicUnity.CrossRepo.Wilken2021.lambdaOp_base_comm
