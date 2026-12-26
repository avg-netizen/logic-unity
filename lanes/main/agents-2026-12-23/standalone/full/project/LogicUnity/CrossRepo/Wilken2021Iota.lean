-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Iota; 272 of 959 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1113, which presents the file).
import LogicUnity.CrossRepo.Wilken2021BaseChange

/-! # Wilken2021Iota

13 of the 57 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`IT`, `iotaT`, `iotaT_eq`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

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

theorem IT.eq_iff {i j : ℕ} {β β' γ γ' : Ordinal.{0}} (hβ : IT Ω Ωα i β β')
    (hγ : IT Ω Ωα j γ γ') : β = γ ↔ β' = γ' :=
  eq_iff_of_lt_iff (hβ.lt_iff L Lα hα hγ) (hγ.lt_iff L Lα hα hβ)

/-- `ι_{τ,α}` is a function. -/
theorem IT.unique {i j : ℕ} {β β' β'' : Ordinal.{0}} (h1 : IT Ω Ωα i β β')
    (h2 : IT Ω Ωα j β β'') : β' = β'' := (h1.eq_iff L Lα hα h2).1 rfl

theorem iotaT_eq {n : ℕ} {β β' : Ordinal.{0}} (h : IT Ω Ωα n β β') : iotaT Ω Ωα β = β' := by
  have hex : ∃ β' n, IT Ω Ωα n β β' := ⟨β', n, h⟩
  unfold iotaT
  rw [dif_pos hex]
  obtain ⟨m, hm⟩ := Classical.choose_spec hex
  exact hm.unique L Lα hα h

end Iota

end LogicUnity.CrossRepo.Wilken2021
