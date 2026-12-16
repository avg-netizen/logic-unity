import LogicUnity.CrossRepo.Gain2VeblenCollapse
import LogicUnity.CrossRepo.FiniteArityVeblen

/-!
# Transfinite `bark` Calibration of `O15Gain2.inner` — Unconditional `φ(Ω, 0, Ω)` and Quaternary Veblen (`φ(1, 0, 0, Ω)`) Lower Bounds on `BOCutSeries.gain 2`

Advances Front 1 (`Gain 2` / A-R1099 & A-R1131 `Gain2VeblenCollapse`) unconditionally in ZFC
(compiling directly against the repository as it stands, with zero inbox imports) by calibrating
`O15Gain2.bark` and `O15Gain2.queryB` at transfinite `S` and non-`.z` dialogue arguments:

1. **Transfinite ternary- and quaternary-Veblen hierarchy above `Ω = ω₁`:**
   - `T α := Sec 1 Ordinal.epsilon α` (for ALL ordinals `α : O`: `T 0 = ε`, `T 1 = Γ`,
     `T (α + 1) = deriv (fun ξ => veblenWith (T α) ξ 0)`, and at limits `λ`, `T λ` enumerates
     the common fixed points `{x | ∀ ξ < λ, T ξ x = x}`).
   - `TΩ α β := T α (Ω + β)`, `vebTΩ α γ β := veblenWith (T α) γ (Ω + β)`,
     `Q β := deriv (fun α => T α 0) (Ω + β)` (`φ(1, 0, 0, Ω + β)`).
   - `nextT γ β := T γ (sInf {x | β < T γ x})` (least element of `Set.range (T γ)` strictly above `β`).

2. **Collapsing function `psiQ` above `Ω = ω₁`:**
   - 7-constructor hull `HullQ a`, countability `smallHullQ`, full interpolation for `vebTΩ`,
     `TΩ`, `Q`, `nextVebWith`, and `nextT`, plus `psiV t x ≤ psiQ t x` and strict monotonicity
     on hull elements.

3. **Uniform single-operator layer-boost (`C_iter 4`):**
   - For EVERY ordinal `α : O` and EVERY `L : Fam U`, `nextTWoodQ α q L` implies
     `nextTWoodQ (α + 1) q (pair (fun u c => c u) L (one (C_iter 4)))`.

4. **Transfinite `bark` / `queryB` calibration (`nextTTestQ`, `nextTSchemeQ`, `queryBNextTQ`):**
   - `C_iter 4` satisfies `nextTTestQ.R 0 0 (one (C_iter 4))`.
   - `C_iter 6 seed` advances any `t ≥ Ω` to `nextT t t` (reaching `TΩ Ω 1 = φ(Ω, 0, Ω + 1)`).
   - `C_iter 7 seed` satisfies `(woodTestQ Q interpΦQ_Q).R 0 0 (one (C_iter 7 seed))`.
   - `dy nu mu 3 seed .z` (`C_iter 8 seed .z`) satisfies `StrongAllQ (deriv Q 0)`, yielding:
     `howardThreshold < r KPRoot ≤ psiV (band Ω) 0 < psiV (deriv gammaΩ 0) 0`
     `< psiQ (⨆ n : ℕ, TΩ n 1) 0 < psiQ (TΩ ω 1) 0 < psiQ (TΩ Ω 1) 0`
     `< psiQ (Q 1) 0 < psiQ (Q (Q 1)) 0 < psiQ (deriv Q 0) 0 ≤ BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2TransfiniteBarkCollapse

open Ordinal Order O10Gain2 O13Gain2 O14Gain2 O15Gain2 Gain2VeblenCollapse
open O6Gain2 hiding bill
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  rangeHierarchy_limit rangeHierarchy_stages rangeHierarchy_diag_normal
  higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec sec_props sec_zero range_sec)
open scoped Ordinal Cardinal

/-! ### Section 1: Transfinite ternary-Veblen (`T`) and quaternary-`Γ` (`Q`) arithmetic -/

private theorem eps_normal : IsNormal (Ordinal.epsilon : O → O) := isNormal_veblen 1

private theorem eps_pos : (0 : O) < Ordinal.epsilon 0 := by
  have h : (0 : O) < ω ^ (0 : O) := opow_pos 0 omega0_pos
  exact h.trans_le (by
    rw [← omega0_opow_epsilon 0]
    exact opow_le_opow_right omega0_pos (zero_le (a := _)))

private theorem normal_eq_of_range_eq {f g : O → O} (hf : IsNormal f) (hg : IsNormal g)
    (hr : Set.range f = Set.range g) : f = g := by
  funext x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hmem : g x ∈ Set.range f := hr ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      have hyx : y < x := hf.strictMono.lt_iff_lt.mp (hy.symm ▸ hlt)
      have heq : g y = g x := (ih y hyx).symm.trans hy
      exact hyx.ne (hg.strictMono.injective heq)
    · by_contra! hlt
      have hmem : f x ∈ Set.range g := hr.symm ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hmem
      have hyx : y < x := hg.strictMono.lt_iff_lt.mp (hy.symm ▸ hlt)
      have heq : f y = f x := (ih y hyx).trans hy
      exact hyx.ne (hf.strictMono.injective heq)

private theorem mem_range_deriv_of_fp {f : O → O} (hf : IsNormal f) {x : O} (hx : f x = x) :
    x ∈ Set.range (deriv f) := by
  let S : Set O := {γ | x ≤ deriv f γ}
  have hne : S.Nonempty := ⟨x, (isNormal_deriv f).strictMono.id_le x⟩
  have hmem : x ≤ deriv f (sInf S) := csInf_mem hne
  refine ⟨sInf S, le_antisymm ?_ hmem⟩
  generalize hγeq : sInf S = γ
  rw [hγeq] at hmem
  by_contra! hlt
  induction γ using Ordinal.limitRecOn with
  | zero =>
    rw [deriv_zero_right] at hlt
    have hle : Ordinal.nfp f 0 ≤ x := Ordinal.nfp_le fun n => by
      induction n with
      | zero => exact zero_le (a := x)
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hf.monotone ih).trans_eq hx
    exact hlt.not_ge hle
  | add_one γ' _ =>
    have hlt' : deriv f γ' < x := by
      by_contra! hge
      have hle' : sInf S ≤ γ' := csInf_le (OrderBot.bddBelow S) hge
      rw [hγeq] at hle'
      exact (lt_add_one γ').not_ge hle'
    rw [deriv_add_one] at hlt
    have hle : Ordinal.nfp f (deriv f γ' + 1) ≤ x := Ordinal.nfp_le fun n => by
      induction n with
      | zero => exact add_one_le_of_lt hlt'
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hf.monotone ih).trans_eq hx
    exact hlt.not_ge hle
  | limit γ' hlim _ =>
    have hle' : deriv f γ' ≤ x := by
      rw [(isNormal_deriv f).apply_of_isSuccLimit hlim]
      exact Ordinal.iSup_le fun ⟨z, hz⟩ => by
        by_contra! hgt
        have hle_z : sInf S ≤ z := csInf_le (OrderBot.bddBelow S) hgt.le
        rw [hγeq] at hle_z
        exact hz.not_ge hle_z
    exact hlt.not_ge hle'

/-- Transfinite ternary-Veblen layer `T α := Sec 1 Ordinal.epsilon α`:
`T 0 = ε`, `T (α + 1) = deriv (fun ξ => veblenWith (T α) ξ 0)`,
and at limit `λ`, `T λ` enumerates `{x | ∀ ξ < λ, T ξ x = x}`. -/
noncomputable def T (α : O) : O → O := Sec 1 Ordinal.epsilon α

/-- Shifted ternary-Veblen layer above `Ω = ω₁`. -/
noncomputable def TΩ (α β : O) : O := T α (Ω + β)

/-- Binary Veblen over layer `T α`, shifted above `Ω`. -/
noncomputable def vebTΩ (α γ β : O) : O := veblenWith (T α) γ (Ω + β)

/-- Quaternary Veblen fixed-point function above `Ω`: `Q β = φ(1, 0, 0, Ω + β)`. -/
noncomputable def Q (β : O) : O := deriv (fun α => T α 0) (Ω + β)

theorem T_eq_rangeHierarchy (α : O) :
    T α = rangeHierarchy (higherDerivative 0) Ordinal.epsilon α :=
  finiteVeblen_eq_rangeHierarchy 0 eps_normal eps_pos α

theorem T_zero : T 0 = Ordinal.epsilon :=
  sec_zero 1 eps_normal eps_pos

theorem T_normal (α : O) : IsNormal (T α) :=
  (sec_props 1 eps_normal eps_pos α).1

theorem T_pos (α : O) (x : O) : 0 < T α x :=
  (sec_props 1 eps_normal eps_pos α).2.1.trans_le ((T_normal α).monotone (zero_le (a := x)))

theorem T_E (α : O) (x : O) : E (T α x) := by
  obtain ⟨y, hy⟩ := range_sec 1 eps_normal eps_pos α ⟨x, rfl⟩
  change E (Sec 1 Ordinal.epsilon α x)
  rw [← hy]
  exact omega0_opow_epsilon y

theorem T_succ (α : O) : T (α + 1) = deriv (fun ξ => veblenWith (T α) ξ 0) := by
  rw [T_eq_rangeHierarchy, rangeHierarchy_succ, ← T_eq_rangeHierarchy]
  rfl

theorem T_fix_of_lt {α β : O} (h : α < β) (x : O) : T α (T β x) = T β x := by
  have hst := rangeHierarchy_stages (higherDerivative_step 0) eps_normal eps_pos β
  simpa [T_eq_rangeHierarchy] using hst.2.2 α h x

theorem T_le_of_le {α β : O} (h : α ≤ β) (x : O) : T α x ≤ T β x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [← T_fix_of_lt hlt x]
    exact (T_normal α).monotone (T_normal β).strictMono.le_apply

theorem T_diag_normal : IsNormal (fun α => T α 0) := by
  have e : (fun α => T α 0) = (fun α => rangeHierarchy (higherDerivative 0) Ordinal.epsilon α 0) := by
    funext α; exact congrFun (T_eq_rangeHierarchy α) 0
  rw [e]
  exact rangeHierarchy_diag_normal (higherDerivative_step 0) eps_normal eps_pos

theorem T_left_le (α x : O) : α ≤ T α x :=
  (T_diag_normal.strictMono.le_apply).trans ((T_normal α).monotone (zero_le (a := x)))

theorem veblenWith_T_diag_normal (α : O) : IsNormal (fun ξ => veblenWith (T α) ξ 0) :=
  isNormal_veblenWith_zero (T_normal α) (T_pos α 0)

theorem T_succ_fix_veblenWith {α γ x : O} (hγ : γ < T (α + 1) x) :
    veblenWith (T α) γ (T (α + 1) x) = T (α + 1) x := by
  have hdiag : veblenWith (T α) (T (α + 1) x) 0 = T (α + 1) x := by
    rw [T_succ]
    exact deriv_fp (veblenWith_T_diag_normal α) x
  have h := veblenWith_veblenWith_of_lt (T_normal α) hγ 0
  rwa [hdiag] at h

theorem T_fix_veblenWith_of_lt {α β γ x : O} (hαβ : α < β) (hγ : γ < T β x) :
    veblenWith (T α) γ (T β x) = T β x := by
  have hle : α + 1 ≤ β := Order.add_one_le_of_lt hαβ
  rcases hle.eq_or_lt with rfl | hlt
  · exact T_succ_fix_veblenWith hγ
  · rw [← T_fix_of_lt hlt x] at hγ ⊢
    exact T_succ_fix_veblenWith hγ

theorem veblenWith_T_normal (α γ : O) : IsNormal (veblenWith (T α) γ) :=
  isNormal_veblenWith (T_normal α) γ

theorem veblenWith_T_E (α γ x : O) : E (veblenWith (T α) γ x) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [veblenWith_zero]; exact T_E α x
  · have hfix := veblenWith_veblenWith_of_lt (T_normal α) (pos_iff_ne_zero.mpr hγ) x
    rw [veblenWith_zero] at hfix
    rw [← hfix]; exact T_E α _

theorem veblenWith_T_in_range_T (α γ x : O) : veblenWith (T α) γ x ∈ Set.range (T α) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [veblenWith_zero]; exact ⟨x, rfl⟩
  · have hfix := veblenWith_veblenWith_of_lt (T_normal α) (pos_iff_ne_zero.mpr hγ) x
    rw [veblenWith_zero] at hfix
    exact ⟨veblenWith (T α) γ x, hfix⟩

theorem veblenWith_T_fix_of_lt {α β γ₁ γ₂ x : O} (hαβ : α < β)
    (hγ : γ₁ < veblenWith (T β) γ₂ x) :
    veblenWith (T α) γ₁ (veblenWith (T β) γ₂ x) = veblenWith (T β) γ₂ x := by
  obtain ⟨y, hy⟩ := veblenWith_T_in_range_T β γ₂ x
  rw [← hy] at hγ ⊢
  exact T_fix_veblenWith_of_lt hαβ hγ

theorem veblenWith_epsilon_eq_veblen (α : O) : veblenWith Ordinal.epsilon α = veblen (1 + α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    funext x; rw [veblenWith_zero, add_zero, veblen_one_eq_epsilon]
  | add_one α ih =>
    rw [veblenWith_add_one eps_normal α, ← add_assoc, veblen_add_one, ih]
  | limit α hlim ih =>
    have h1 : IsNormal (veblenWith Ordinal.epsilon α) := isNormal_veblenWith eps_normal α
    have h2 : IsNormal (veblen (1 + α)) := isNormal_veblen (1 + α)
    have hne : α ≠ 0 := hlim.pos.ne'
    have hpos1 : (0 : O) < 1 + α := zero_lt_one.trans (lt_add_of_pos_right 1 hlim.pos)
    have hrange : Set.range (veblenWith Ordinal.epsilon α) = Set.range (veblen (1 + α)) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have hfix : ∀ ξ < 1 + α, veblen ξ (veblenWith Ordinal.epsilon α x) =
            veblenWith Ordinal.epsilon α x := by
          intro ξ hξ
          rcases lt_or_ge ξ 1 with h0 | h1le
          · have hξ0 : ξ = 0 := Order.lt_one_iff.mp h0
            subst hξ0
            have hε := veblenWith_veblenWith_of_lt eps_normal hlim.pos x
            rw [veblenWith_zero] at hε
            have : ω ^ (veblenWith Ordinal.epsilon α x) = veblenWith Ordinal.epsilon α x := by
              rw [← hε]; exact omega0_opow_epsilon _
            simpa [veblen_zero_apply] using this
          · have hξeq : 1 + (ξ - 1) = ξ := Ordinal.add_sub_cancel_of_le h1le
            have hδα : ξ - 1 < α := (add_lt_add_iff_left 1).mp (hξeq.symm ▸ hξ)
            rw [← hξeq, ← ih (ξ - 1) hδα]
            exact veblenWith_veblenWith_of_lt eps_normal hδα x
        exact exists_veblen_eq_of_fix hpos1 hfix
      · rintro ⟨x, rfl⟩
        have hfix : ∀ δ < α, veblenWith Ordinal.epsilon δ (veblen (1 + α) x) =
            veblen (1 + α) x := by
          intro δ hδ
          rw [ih δ hδ]
          exact veblen_veblen_of_lt ((add_lt_add_iff_left 1).mpr hδ) x
        rw [veblenWith_of_ne_zero Ordinal.epsilon hne]
        let S : Set O := {z | veblen (1 + α) x ≤ derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) z}
        have hnorm : IsNormal (derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1)) :=
          isNormal_derivFamily _
        have hneS : S.Nonempty := ⟨veblen (1 + α) x, hnorm.strictMono.id_le _⟩
        have hmem : veblen (1 + α) x ≤ derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) (sInf S) :=
          csInf_mem hneS
        refine ⟨sInf S, le_antisymm ?_ hmem⟩
        generalize hz : sInf S = z
        rw [hz] at hmem
        by_contra! hlt
        induction z using Ordinal.limitRecOn with
        | zero =>
          rw [derivFamily_zero] at hlt
          have hle : Ordinal.nfpFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) 0 ≤
              veblen (1 + α) x := Ordinal.nfpFamily_le fun l => by
            induction l with
            | nil => exact zero_le (a := _)
            | cons ξ l ihl =>
              simp only [List.foldr_cons]
              exact ((isNormal_veblenWith eps_normal ξ.1).monotone ihl).trans_eq (hfix ξ.1 ξ.2)
          exact hlt.not_ge hle
        | add_one z' _ =>
          have hlt' : derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) z' < veblen (1 + α) x := by
            by_contra! hge
            have hle' : sInf S ≤ z' := csInf_le (OrderBot.bddBelow S) hge
            rw [hz] at hle'
            exact (lt_add_one z').not_ge hle'
          rw [derivFamily_add_one] at hlt
          have hle : Ordinal.nfpFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1)
              (derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) z' + 1) ≤
              veblen (1 + α) x := Ordinal.nfpFamily_le fun l => by
            induction l with
            | nil => exact add_one_le_of_lt hlt'
            | cons ξ l ihl =>
              simp only [List.foldr_cons]
              exact ((isNormal_veblenWith eps_normal ξ.1).monotone ihl).trans_eq (hfix ξ.1 ξ.2)
          exact hlt.not_ge hle
        | limit z' hlimz _ =>
          have hle' : derivFamily (fun ξ : Set.Iio α => veblenWith Ordinal.epsilon ξ.1) z' ≤ veblen (1 + α) x := by
            rw [hnorm.apply_of_isSuccLimit hlimz]
            exact Ordinal.iSup_le fun ⟨w, hw⟩ => by
              by_contra! hgt
              have hle_w : sInf S ≤ w := csInf_le (OrderBot.bddBelow S) hgt.le
              rw [hz] at hle_w
              exact hw.not_ge hle_w
          exact hlt.not_ge hle'
    exact normal_eq_of_range_eq h1 h2 hrange

theorem vebTΩ_zero_eq_vebΩ (α β : O) : vebTΩ 0 α β = vebΩ α β := by
  rw [vebTΩ, T_zero, veblenWith_epsilon_eq_veblen, vebΩ]

theorem TΩ_zero_eq_band (β : O) : TΩ 0 β = band β := by
  rw [TΩ, T_zero, band]

private theorem one_add_eq_self_of_omega0_le {y : O} (h : ω ≤ y) : 1 + y = y := by
  rw [← Ordinal.add_sub_cancel_of_le h, ← add_assoc, one_add_omega0]

theorem TΩ_one_eq_gammaΩ (β : O) : TΩ 1 β = gammaΩ β := by
  rw [TΩ, gammaΩ, show (1 : O) = 0 + 1 by simp, T_succ, T_zero]
  have h1 : IsNormal (deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0)) :=
    isNormal_deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0)
  have h2 : IsNormal (deriv (fun ξ => veblen ξ 0)) :=
    isNormal_deriv (fun ξ => veblen ξ 0)
  have h1e : ω ≤ veblen 1 0 := by
    rw [veblen_one_eq_epsilon]
    calc ω = ω ^ (1 : O) := (opow_one ω).symm
      _ ≤ ω ^ (Ordinal.epsilon 0) :=
          opow_le_opow_right omega0_pos (by simpa using add_one_le_of_lt eps_pos)
      _ = Ordinal.epsilon 0 := omega0_opow_epsilon 0
  have hrange : Set.range (deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0)) =
      Set.range (deriv (fun ξ => veblen ξ 0)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hfp : veblenWith Ordinal.epsilon (deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0) x) 0 =
          deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0) x :=
        deriv_fp (isNormal_veblenWith_zero eps_normal eps_pos) x
      rw [veblenWith_epsilon_eq_veblen] at hfp
      have hle : ω ≤ deriv (fun ξ => veblenWith Ordinal.epsilon ξ 0) x := by
        rw [← hfp]; exact h1e.trans (veblen_mono_left le_self_add 0)
      rw [one_add_eq_self_of_omega0_le hle] at hfp
      exact mem_range_deriv_of_fp veblen_zero_normal hfp
    · rintro ⟨x, rfl⟩
      have hfp : veblen (deriv (fun ξ => veblen ξ 0) x) 0 = deriv (fun ξ => veblen ξ 0) x :=
        deriv_fp veblen_zero_normal x
      have hle : ω ≤ deriv (fun ξ => veblen ξ 0) x := by
        rw [← hfp]
        by_contra hlt
        push Not at hlt
        have hy1 : deriv (fun ξ => veblen ξ 0) x < 1 := by
          by_contra hge
          push Not at hge
          exact not_lt.mpr (h1e.trans (veblen_mono_left hge 0)) hlt
        have hy0 : deriv (fun ξ => veblen ξ 0) x = 0 := Order.lt_one_iff.mp hy1
        rw [hy0, veblen_zero_apply, opow_zero] at hfp
        exact zero_ne_one hfp.symm
      have hfp' : veblenWith Ordinal.epsilon (deriv (fun ξ => veblen ξ 0) x) 0 =
          deriv (fun ξ => veblen ξ 0) x := by
        rw [veblenWith_epsilon_eq_veblen, one_add_eq_self_of_omega0_le hle, hfp]
      exact mem_range_deriv_of_fp (isNormal_veblenWith_zero eps_normal eps_pos) hfp'
  exact congrFun (normal_eq_of_range_eq h1 h2 hrange) (Ω + β)

theorem TΩ_normal (α : O) : IsNormal (TΩ α) :=
  (T_normal α).comp (isNormal_add_right Ω)

theorem vebTΩ_normal (α γ : O) : IsNormal (vebTΩ α γ) :=
  (veblenWith_T_normal α γ).comp (isNormal_add_right Ω)

theorem vebTΩ_zero_eq_TΩ (α β : O) : vebTΩ α 0 β = TΩ α β := by
  rw [vebTΩ, veblenWith_zero, TΩ]

theorem vebTΩ_E (α γ β : O) : E (vebTΩ α γ β) :=
  veblenWith_T_E α γ (Ω + β)

theorem vebTΩ_ge_Omega (α γ β : O) : Ω ≤ vebTΩ α γ β :=
  le_self_add.trans ((veblenWith_T_normal α γ).strictMono.id_le _)

theorem vebTΩ_gt_Omega_of_pos (α γ : O) {β : O} (hβ : 0 < β) : Ω < vebTΩ α γ β :=
  (lt_add_of_pos_right Ω hβ).trans_le ((veblenWith_T_normal α γ).strictMono.id_le _)

theorem vebTΩ_left_le (α γ β : O) : γ ≤ vebTΩ α γ β :=
  left_le_veblenWith (T_normal α) (T_pos α 0) γ (Ω + β)

theorem vebTΩ_layer_le (α γ β : O) : α ≤ vebTΩ α γ β := by
  obtain ⟨y, hy⟩ := veblenWith_T_in_range_T α γ (Ω + β)
  rw [vebTΩ, ← hy]; exact T_left_le α y

theorem Q_normal : IsNormal Q :=
  (isNormal_deriv (fun α => T α 0)).comp (isNormal_add_right Ω)

theorem Q_ge_Omega (β : O) : Ω ≤ Q β :=
  le_self_add.trans ((isNormal_deriv (fun α => T α 0)).strictMono.id_le _)

theorem Q_gt_Omega_of_pos {β : O} (hβ : 0 < β) : Ω < Q β :=
  (lt_add_of_pos_right Ω hβ).trans_le ((isNormal_deriv (fun α => T α 0)).strictMono.id_le _)

theorem Q_fix_T_zero (β : O) : T (Q β) 0 = Q β :=
  deriv_fp T_diag_normal (Ω + β)

theorem Q_E (β : O) : E (Q β) := by
  rw [← Q_fix_T_zero β]; exact T_E (Q β) 0

theorem Q_fix_T {α β : O} (hα : α < Q β) : T α (Q β) = Q β := by
  have h := T_fix_of_lt hα 0
  rwa [Q_fix_T_zero β] at h

theorem Q_fix_veblenWith {α γ β : O} (hα : α < Q β) (hγ : γ < Q β) :
    veblenWith (T α) γ (Q β) = Q β := by
  have hγ' : γ < T (Q β) 0 := by rwa [Q_fix_T_zero β]
  have h := T_fix_veblenWith_of_lt hα hγ'
  rwa [Q_fix_T_zero β] at h

/-- `T` at a limit ordinal `λ` enumerates the common fixed points of `{T ξ | ξ < λ}`. -/
theorem range_T_limit {l : O} (hl : IsSuccLimit l) :
    Set.range (T l) = {x : O | ∀ ξ < l, T ξ x = x} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ ξ hξ
    exact T_fix_of_lt hξ y
  · intro hx
    rw [T_eq_rangeHierarchy, rangeHierarchy_limit (higherDerivative 0) Ordinal.epsilon hl]
    let S : Set O := {z | ∀ j < l, z ∈ Set.range (rangeHierarchy (higherDerivative 0) Ordinal.epsilon j)}
    have hmem : x ∈ S := by
      intro ξ hξ
      rw [← T_eq_rangeHierarchy]
      exact ⟨x, hx ξ hξ⟩
    have hunb : ¬BddAbove S := by
      rintro ⟨a, ha⟩
      have hmem_Tl : T l (a + 1) ∈ S := by
        intro ξ hξ
        rw [← T_eq_rangeHierarchy]
        exact ⟨T l (a + 1), T_fix_of_lt hξ (a + 1)⟩
      exact not_lt.mpr (ha hmem_Tl) ((lt_add_one a).trans_le ((T_normal l).strictMono.le_apply))
    change x ∈ Set.range (Ordinal.enumOrd S)
    rwa [Ordinal.range_enumOrd hunb]

/-! ### `nextVebWith` and `nextT` -/

/-- Least ordinal `> β` closed under `veblenWith (T α) ξ` for all `ξ < γ`. -/
noncomputable def nextVebWith (α γ β : O) : O :=
  Ordinal.nfpFamily (fun ξ : Set.Iio γ => veblenWith (T α) ξ.1) (β + 1)

theorem add_one_le_nextVebWith (α γ β : O) : β + 1 ≤ nextVebWith α γ β :=
  Ordinal.le_nfpFamily _ _

theorem lt_nextVebWith (α γ β : O) : β < nextVebWith α γ β :=
  (lt_add_one β).trans_le (add_one_le_nextVebWith α γ β)

theorem veblenWith_nextVebWith {α γ ξ β : O} (hξ : ξ < γ) :
    veblenWith (T α) ξ (nextVebWith α γ β) = nextVebWith α γ β := by
  refine le_antisymm ?_ ((veblenWith_T_normal α ξ).strictMono.id_le _)
  rw [nextVebWith, Ordinal.nfpFamily,
      Order.IsNormal.map_iSup (veblenWith_T_normal α ξ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun l => ?_
  exact Ordinal.le_iSup
    (fun l : List (Set.Iio γ) => l.foldr (fun x => veblenWith (T α) x.1) (β + 1)) (⟨ξ, hξ⟩ :: l)

theorem nextVebWith_le_of_fix {α γ β x : O} (hβ : β + 1 ≤ x)
    (hfix : ∀ ξ < γ, veblenWith (T α) ξ x = x) : nextVebWith α γ β ≤ x := by
  refine Ordinal.nfpFamily_le fun l => ?_
  induction l with
  | nil => exact hβ
  | cons ξ l ihl =>
    simp only [List.foldr_cons]
    exact ((veblenWith_T_normal α ξ.1).monotone ihl).trans_eq (hfix ξ.1 ξ.2)

theorem nextVebWith_mono_left {α γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) (β : O) :
    nextVebWith α γ₁ β ≤ nextVebWith α γ₂ β :=
  nextVebWith_le_of_fix (add_one_le_nextVebWith α γ₂ β)
    (fun _ hξ => veblenWith_nextVebWith (hξ.trans_le h))

theorem nextVebWith_E {α γ β : O} (hγ : 0 < γ) : E (nextVebWith α γ β) := by
  have hfix : T α (nextVebWith α γ β) = nextVebWith α γ β := by
    simpa [veblenWith_zero] using veblenWith_nextVebWith (α := α) (β := β) hγ
  rw [← hfix]; exact T_E α _

theorem veblenWith_T_mono_left (α : O) {γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) (x : O) :
    veblenWith (T α) γ₁ x ≤ veblenWith (T α) γ₂ x := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [← veblenWith_veblenWith_of_lt (T_normal α) hlt x]
    exact (veblenWith_T_normal α γ₁).monotone ((veblenWith_T_normal α γ₂).strictMono.id_le x)

theorem nextVebWith_add_one_eq_nfp (α γ β : O) :
    nextVebWith α (γ + 1) β = ⨆ n : ℕ, (veblenWith (T α) γ)^[n] (β + 1) := by
  refine le_antisymm ?_ ?_
  · let L := ⨆ n : ℕ, (veblenWith (T α) γ)^[n] (β + 1)
    have h0 : β + 1 ≤ L := Ordinal.le_iSup (fun n : ℕ => (veblenWith (T α) γ)^[n] (β + 1)) 0
    have hfixγ : veblenWith (T α) γ L = L := by
      refine le_antisymm ?_ ((veblenWith_T_normal α γ).strictMono.id_le L)
      rw [Order.IsNormal.map_iSup (veblenWith_T_normal α γ) Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      rw [← Function.iterate_succ_apply' (veblenWith (T α) γ) n (β + 1)]
      exact Ordinal.le_iSup (fun n : ℕ => (veblenWith (T α) γ)^[n] (β + 1)) (n + 1)
    refine nextVebWith_le_of_fix h0 fun ξ hξ => ?_
    rcases (lt_add_one_iff.mp hξ).eq_or_lt with rfl | hlt
    · exact hfixγ
    · change veblenWith (T α) ξ L = L
      rw [← hfixγ, veblenWith_veblenWith_of_lt (T_normal α) hlt]
  · refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero => exact add_one_le_nextVebWith α (γ + 1) β
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((veblenWith_T_normal α γ).monotone ih).trans_eq (veblenWith_nextVebWith (lt_add_one γ))

theorem nextVebWith_le_iSup_of_limit {α lam : O} (hpos : 0 < lam)
    (hlim : ∀ γ < lam, γ + 1 < lam) (β : O) :
    nextVebWith α lam β ≤ ⨆ γ : Set.Iio lam, veblenWith (T α) γ.1 (β + 1) := by
  let L := ⨆ γ : Set.Iio lam, veblenWith (T α) γ.1 (β + 1)
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hpos⟩⟩
  have h0 : β + 1 ≤ L :=
    ((veblenWith_T_normal α 0).strictMono.id_le _).trans
      (Ordinal.le_iSup (fun γ : Set.Iio lam => veblenWith (T α) γ.1 (β + 1)) ⟨0, hpos⟩)
  refine nextVebWith_le_of_fix h0 fun γ hγ => ?_
  refine le_antisymm ?_ ((veblenWith_T_normal α γ).strictMono.id_le L)
  rw [Order.IsNormal.map_iSup (veblenWith_T_normal α γ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun δ => ?_
  rcases lt_or_ge γ δ.1 with hlt | hge
  · rw [veblenWith_veblenWith_of_lt (T_normal α) hlt]
    exact Ordinal.le_iSup (fun γ : Set.Iio lam => veblenWith (T α) γ.1 (β + 1)) δ
  · have hsucc : γ + 1 < lam := hlim γ hγ
    have h1 : veblenWith (T α) δ.1 (β + 1) ≤ veblenWith (T α) (γ + 1) (β + 1) :=
      veblenWith_T_mono_left α (hge.trans (lt_add_one γ).le) _
    calc veblenWith (T α) γ (veblenWith (T α) δ.1 (β + 1))
        ≤ veblenWith (T α) γ (veblenWith (T α) (γ + 1) (β + 1)) :=
          (veblenWith_T_normal α γ).monotone h1
      _ = veblenWith (T α) (γ + 1) (β + 1) :=
          veblenWith_veblenWith_of_lt (T_normal α) (lt_add_one γ) _
      _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => veblenWith (T α) γ.1 (β + 1)) ⟨γ + 1, hsucc⟩

theorem nextVebWith_veblenWith {α γ : O} (hγ : 0 < γ) (δ : O) :
    nextVebWith α γ (veblenWith (T α) γ δ) = veblenWith (T α) γ (δ + 1) := by
  rw [veblenWith_of_ne_zero (T α) hγ.ne', derivFamily_add_one,
      ← veblenWith_of_ne_zero (T α) hγ.ne', nextVebWith]

/-- Least ordinal in `Set.range (T γ)` strictly above `β`. -/
noncomputable def nextT (γ β : O) : O :=
  T γ (sInf {x : O | β < T γ x})

theorem nextT_set_nonempty (γ β : O) : ({x : O | β < T γ x}).Nonempty :=
  ⟨β + 1, (lt_add_one β).trans_le ((T_normal γ).strictMono.id_le _)⟩

theorem lt_nextT (γ β : O) : β < nextT γ β :=
  csInf_mem (nextT_set_nonempty γ β)

theorem add_one_le_nextT (γ β : O) : β + 1 ≤ nextT γ β :=
  add_one_le_of_lt (lt_nextT γ β)

theorem nextT_in_range (γ β : O) : ∃ x, T γ x = nextT γ β :=
  ⟨sInf {x : O | β < T γ x}, rfl⟩

theorem nextT_E (γ β : O) : E (nextT γ β) :=
  T_E γ _

theorem nextT_le_of_mem_range {γ β y : O} (h : β < T γ y) : nextT γ β ≤ T γ y :=
  (T_normal γ).monotone (csInf_le (OrderBot.bddBelow _) h)

theorem nextT_TΩ (γ x : O) : nextT γ (TΩ γ x) = TΩ γ (x + 1) := by
  refine le_antisymm ?_ ?_
  · apply nextT_le_of_mem_range
    exact (T_normal γ).strictMono (by rw [← add_assoc]; exact lt_add_one _)
  · have hlt : T γ (Ω + x) < T γ (sInf {z : O | TΩ γ x < T γ z}) := lt_nextT γ (TΩ γ x)
    have hlt' : Ω + x < sInf {z : O | TΩ γ x < T γ z} :=
      (T_normal γ).strictMono.lt_iff_lt.mp hlt
    rw [TΩ, ← add_assoc]
    exact (T_normal γ).monotone (add_one_le_of_lt hlt')

theorem nextT_mono_left {γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) (β : O) : nextT γ₁ β ≤ nextT γ₂ β := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hfix : T γ₁ (nextT γ₂ β) = nextT γ₂ β := T_fix_of_lt hlt _
    rw [← hfix]
    exact nextT_le_of_mem_range (hfix.symm ▸ lt_nextT γ₂ β)

theorem nextT_zero_le_nfp (β : O) :
    nextT 0 β ≤ ⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (β + 1) := by
  let L := ⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (β + 1)
  have hβ : β < L :=
    (lt_add_one β).trans_le (Ordinal.le_iSup (fun n : ℕ => (fun x : O => ω ^ x)^[n] (β + 1)) 0)
  have hfix : ω ^ L = L := by
    refine le_antisymm ?_ (right_le_opow L one_lt_omega0)
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    rw [← Function.iterate_succ_apply' (fun x : O => ω ^ x) n (β + 1)]
    exact Ordinal.le_iSup (fun n : ℕ => (fun x : O => ω ^ x)^[n] (β + 1)) (n + 1)
  have hmem : L ∈ Set.range (T 0) := by
    rw [T_zero]
    have heq : (Ordinal.epsilon : O → O) = deriv (fun x => ω ^ x) := by
      funext z
      rw [← veblen_one_eq_epsilon z, show (1 : O) = 0 + 1 by simp, veblen_add_one]
      congr 1; funext x; exact veblen_zero_apply x
    rw [heq]
    exact mem_range_deriv_of_fp (isNormal_opow one_lt_omega0) hfix
  obtain ⟨y, hy⟩ := hmem
  change nextT 0 β ≤ L
  rw [← hy] at hβ ⊢
  exact nextT_le_of_mem_range hβ

theorem nextT_succ_le_of_fix {α β x : O} (hβ : β < x) (hfix : veblenWith (T α) x 0 = x) :
    nextT (α + 1) β ≤ x := by
  have hmem : x ∈ Set.range (T (α + 1)) := by
    rw [T_succ]
    exact mem_range_deriv_of_fp (veblenWith_T_diag_normal α) hfix
  obtain ⟨y, hy⟩ := hmem
  rw [← hy] at hβ ⊢
  exact nextT_le_of_mem_range hβ

theorem nextT_limit_le_iSup {lam : O} (hlim : IsSuccLimit lam) (β : O) :
    nextT lam β ≤ ⨆ γ : Set.Iio lam, nextT γ.1 β := by
  let L := ⨆ γ : Set.Iio lam, nextT γ.1 β
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.pos⟩⟩
  have hβ : β < L :=
    (lt_nextT 0 β).trans_le (Ordinal.le_iSup (fun γ : Set.Iio lam => nextT γ.1 β) ⟨0, hlim.pos⟩)
  have hfix : ∀ ξ < lam, T ξ L = L := by
    intro ξ hξ
    refine le_antisymm ?_ ((T_normal ξ).strictMono.id_le L)
    rw [Order.IsNormal.map_iSup (T_normal ξ) Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun γ => ?_
    let δ : O := max (ξ + 1) γ.1
    have hδ : δ < lam := max_lt (hlim.add_one_lt hξ) γ.2
    have hξδ : ξ < δ := (lt_add_one ξ).trans_le (le_max_left ..)
    calc T ξ (nextT γ.1 β)
        ≤ T ξ (nextT δ β) := (T_normal ξ).monotone (nextT_mono_left (le_max_right ..) β)
      _ = nextT δ β := T_fix_of_lt hξδ _
      _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => nextT γ.1 β) ⟨δ, hδ⟩
  have hmem : L ∈ Set.range (T lam) := by
    rw [range_T_limit hlim]; exact hfix
  obtain ⟨y, hy⟩ := hmem
  change nextT lam β ≤ L
  rw [← hy] at hβ ⊢
  exact nextT_le_of_mem_range hβ

/-! ### Section 2: Collapsing Hull `HullQ`, `psiQ`, and Interpolation -/

inductive HullQ (a : O) : O → Prop
  | zero : HullQ a 0
  | old {x : O} : x < a → HullQ a x
  | top : HullQ a Ω
  | add {x y : O} : HullQ a x → HullQ a y → HullQ a (x + y)
  | exp {x : O} : HullQ a x → HullQ a (ω ^ x)
  | vebT {α γ β : O} : HullQ a α → HullQ a γ → HullQ a β → HullQ a (vebTΩ α γ β)
  | q {β : O} : HullQ a β → HullQ a (Q β)

theorem HullQ.up {a b t : O} (d : HullQ a t) (h : a ≤ b) : HullQ b t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | vebT _ _ _ r s u => exact .vebT r s u
  | q _ r => exact .q r

theorem HullQ.one {a : O} : HullQ a 1 := by
  rw [← opow_zero (ω : O)]; exact .exp .zero

theorem HullQ.nat {a : O} (n : ℕ) : HullQ a (n : O) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [Nat.cast_succ]; exact .add ih .one

theorem HullQ.omega {a : O} : HullQ a ω := by
  rw [← opow_one (ω : O)]; exact .exp .one

theorem HullQ.tΩ {a α β : O} (hα : HullQ a α) (hβ : HullQ a β) : HullQ a (TΩ α β) := by
  rw [← vebTΩ_zero_eq_TΩ]; exact .vebT hα .zero hβ

theorem HullQ.of_hullV {a t : O} (d : HullV a t) : HullQ a t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old l
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ r s => rw [← vebTΩ_zero_eq_vebΩ]; exact .vebT .zero r s
  | gam _ r => rw [← TΩ_one_eq_gammaΩ]; exact .tΩ .one r

private theorem finiteSupportQ {f : ℕ → O} (m : Monotone f) {t : O}
    (d : HullQ (⨆ n, f n) t) : ∃ n, HullQ (f n) t := by
  induction d with
  | zero => exact ⟨0, .zero⟩
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | top => exact ⟨0, .top⟩
  | add _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .exp h⟩
  | vebT _ _ _ r s u =>
    obtain ⟨i, hi⟩ := r; obtain ⟨j, hj⟩ := s; obtain ⟨k, hk⟩ := u
    refine ⟨max i (max j k), .vebT ?_ ?_ ?_⟩
    · exact hi.up (m (le_max_left ..))
    · exact hj.up (m ((le_max_left j k).trans (le_max_right ..)))
    · exact hk.up (m ((le_max_right j k).trans (le_max_right ..)))
  | q _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .q h⟩

private theorem smallHullQ {a : O} (h : a < Ω) : Set.Countable {t | HullQ a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (s : Set O) :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪
      Set.image2 (fun p β => vebTΩ p.1 p.2 β) (s ×ˢ s) s ∪ Q '' s
  let f (n : ℕ) := step^[n] ({0} ∪ Set.Iio a ∪ {Ω})
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl (Or.inl l)))
  have d (n : ℕ) : (f n).Countable := by
    induction n with
    | zero => exact ((Set.countable_singleton _).union c).union (Set.countable_singleton _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union
        ((ih.prod ih).image2 ih _)).union (ih.image _)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change HullQ a z at hz
  induction hz with
  | zero => exact ⟨0, Or.inl (Or.inl rfl)⟩
  | old l => exact ⟨0, Or.inl (Or.inr l)⟩
  | top => exact ⟨0, Or.inr rfl⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩)))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, hj, rfl⟩))
  | vebT _ _ _ r s u =>
    obtain ⟨i, hi⟩ := r; obtain ⟨j, hj⟩ := s; obtain ⟨k, hk⟩ := u
    let M := max i (max j k)
    refine ⟨M + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    refine Or.inl (Or.inr ⟨⟨_, _⟩, ⟨m (le_max_left ..) hi,
      m ((le_max_left j k).trans (le_max_right ..)) hj⟩,
      _, m ((le_max_right j k).trans (le_max_right ..)) hk, rfl⟩)
  | q _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨_, hj, rfl⟩

theorem oldHullQ {a z : O} (e : E a) (d : HullQ a z) (l : z < Ω) : z < a := by
  induction d with
  | zero => exact ep e
  | old b => exact b
  | top => exact False.elim l.false
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | vebT _ _ _ _ _ _ => exact False.elim (l.not_ge (vebTΩ_ge_Omega _ _ _))
  | q _ _ => exact False.elim (l.not_ge (Q_ge_Omega _))

theorem interpolateQ {a z t : O} (_e : E a) (d : HullQ a z) (p : 0 < t) (v : O)
    (l : z < v + ω ^ t) : ∃ y < t, HullQ a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : HullQ a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, HullQ a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, p, .zero, b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  have atomE {w : O} (ew : E w) (c : HullQ a w) {u : O} (h : w < u + ω ^ t) :
      ∃ y < t, HullQ a y ∧ w < u + ω ^ (y + 1) := by
    rw [← ew] at h ⊢
    exact atom c h
  induction d generalizing v with
  | zero =>
    exact ⟨0, p, .zero, (opow_pos _ omega0_pos).trans_le le_add_self⟩
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y, u, m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    have hΩE : E Ω := by
      simpa [veblen_zero_apply] using veblen_Omega_of_lt (α := 0) (omega_pos 1)
    exact atomE hΩE .top l
  | exp c =>
    exact atom c l
  | vebT cα cγ cβ =>
    exact atomE (vebTΩ_E _ _ _) (.vebT cα cγ cβ) l
  | q cβ =>
    exact atomE (Q_E _) (.q cβ) l
  | @add x y cx cy r s =>
    rcases le_or_gt x v with b | b
    · have hl' : y < (v - x) + ω ^ t := (add_lt_add_iff_left x).mp
        (by rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b])
      obtain ⟨j, w, g, m⟩ := s (v - x) hl'
      refine ⟨j, w, g, ?_⟩
      have m' := (add_lt_add_iff_left x).mpr m
      rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b] at m'
    obtain ⟨i, u, c, f⟩ := r v (le_self_add.trans_lt l)
    have hyl : y < 0 + ω ^ t := by
      rw [zero_add]
      have h1 : (x - v) + y < ω ^ t := (add_lt_add_iff_left v).mp
        (by rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b.le])
      exact le_add_self.trans_lt h1
    obtain ⟨j, w, g, m⟩ := s 0 hyl
    have inc {d e' : O} (h : d ≤ e') : ω ^ (d + 1) ≤ ω ^ (e' + 1) :=
      opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j, max_lt u w, by rcases le_total i j with h | h; rw [max_eq_right h]; exact g; rw [max_eq_left h]; exact c, ?_⟩
    have f' : x < v + ω ^ (max i j + 1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x - v < ω ^ (max i j + 1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b.le])
    have m' : y < ω ^ (max i j + 1) := by
      rw [zero_add] at m; exact m.trans_le (inc (le_max_right ..))
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b.le] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q m')

/-- Abstract interpolation property for normal target functions `Φ` with respect to `HullQ`. -/
structure InterpΦQ (Φ : O → O) : Prop where
  normal : IsNormal Φ
  interp : ∀ {a z t v}, E a → HullQ a z → 0 < t → z < Φ (v + ω ^ t) →
    ∃ y < t, HullQ a y ∧ z < Φ (v + ω ^ (y + 1))

theorem interpΦQ_id : InterpΦQ id where
  normal := Order.IsNormal.id
  interp := fun e d p hz => interpolateQ e d p _ hz

/-- `fun β => T α (z₀ + β)` satisfies `InterpΦQ` whenever `Ω ≤ T α z₀`. -/
theorem interpΦQ_T_shift (α z₀ : O) (hz₀ : Ω ≤ T α z₀) :
    InterpΦQ (fun β => T α (z₀ + β)) where
  normal := (T_normal α).comp (isNormal_add_right z₀)
  interp := by
    intro a z t v e d p hz
    have hnorm : IsNormal (fun β => T α (z₀ + β)) := (T_normal α).comp (isNormal_add_right z₀)
    have hgt (y : O) : Ω < T α (z₀ + (v + ω ^ (y + 1))) :=
      hz₀.trans_lt ((T_normal α).strictMono (lt_add_of_pos_right z₀
        (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)))
    have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
        T α (z₀ + (v + ω ^ (y₁ + 1))) ≤ T α (z₀ + (v + ω ^ (y₂ + 1))) :=
      hnorm.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ z₀ + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ T α (z₀ + (v + ω ^ (x + 1))) := (T_normal α).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre (hnorm.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (T_E α _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (T_E α _) l⟩
    | @vebT α' γ' β' cα' cγ' cβ' _ ihγ' ihβ' =>
      rcases lt_trichotomy α' α with hlt | rfl | hgtα
      · have hγlt : γ' < T α (z₀ + (v + ω ^ t)) := (vebTΩ_left_le α' γ' β').trans_lt hz
        have hβlt : β' < T α (z₀ + (v + ω ^ t)) :=
          (le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz
        obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihγ' hγlt
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullQ a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullQ a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullQ a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : γ' < T α (z₀ + (v + ω ^ (y + 1))) := l₁.trans_le (hmono (le_max_left ..))
        have l₂' : β' < T α (z₀ + (v + ω ^ (y + 1))) := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebTΩ, ← T_fix_veblenWith_of_lt hlt l₁']
        exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (T_E α _) (hgt y) l₂')
      · rcases eq_zero_or_pos γ' with rfl | hγpos
        · rw [vebTΩ_zero_eq_TΩ, TΩ] at hz ⊢
          have hlt2 : Ω + β' < z₀ + v + ω ^ t := by
            rw [add_assoc]; exact (T_normal α').strictMono.lt_iff_lt.mp hz
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.add .top cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, (T_normal α').strictMono l⟩
        · have hfix : T α' (vebTΩ α' γ' β') = vebTΩ α' γ' β' := by
            simpa [veblenWith_zero, vebTΩ] using veblenWith_veblenWith_of_lt (T_normal α') hγpos (Ω + β')
          have hlt2 : vebTΩ α' γ' β' < z₀ + v + ω ^ t := by
            rw [add_assoc]; exact (T_normal α').strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.vebT cα' cγ' cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, l.trans_le ((T_normal α').strictMono.id_le _)⟩
      · have hfix : T α (vebTΩ α' γ' β') = vebTΩ α' γ' β' := by
          obtain ⟨w, hw⟩ := veblenWith_T_in_range_T α' γ' (Ω + β')
          rw [vebTΩ, ← hw]; exact T_fix_of_lt hgtα w
        have hlt2 : vebTΩ α' γ' β' < z₀ + v + ω ^ t := by
          rw [add_assoc]; exact (T_normal α).strictMono.lt_iff_lt.mp (by rwa [hfix])
        obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.vebT cα' cγ' cβ') p (z₀ + v) hlt2
        rw [add_assoc] at l
        exact ⟨y, hy, hc, l.trans_le ((T_normal α).strictMono.id_le _)⟩
    | @q β' cβ' _ =>
      rcases lt_or_ge α (Q β') with hlt | hle
      · have hlt2 : Q β' < z₀ + v + ω ^ t := by
          rw [add_assoc]; exact (T_normal α).strictMono.lt_iff_lt.mp (by rwa [Q_fix_T hlt])
        obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.q cβ') p (z₀ + v) hlt2
        rw [add_assoc] at l
        exact ⟨y, hy, hc, l.trans_le ((T_normal α).strictMono.id_le _)⟩
      · refine ⟨0, p, .zero, ?_⟩
        calc Q β' ≤ α := hle
          _ ≤ T α z₀ := T_left_le α z₀
          _ < T α (z₀ + (v + ω ^ (0 + 1))) := (T_normal α).strictMono (lt_add_of_pos_right z₀
              (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self))

/-- `fun β => veblenWith (T α) γ (z₀ + β)` satisfies `InterpΦQ` whenever `Ω ≤ veblenWith (T α) γ z₀`. -/
theorem interpΦQ_veblenWith_T_shift (α γ z₀ : O) (hz₀ : Ω ≤ veblenWith (T α) γ z₀) :
    InterpΦQ (fun β => veblenWith (T α) γ (z₀ + β)) where
  normal := (veblenWith_T_normal α γ).comp (isNormal_add_right z₀)
  interp := by
    intro a z t v e d p hz
    have hnorm : IsNormal (fun β => veblenWith (T α) γ (z₀ + β)) :=
      (veblenWith_T_normal α γ).comp (isNormal_add_right z₀)
    have hgt (y : O) : Ω < veblenWith (T α) γ (z₀ + (v + ω ^ (y + 1))) :=
      hz₀.trans_lt ((veblenWith_T_normal α γ).strictMono (lt_add_of_pos_right z₀
        (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)))
    have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
        veblenWith (T α) γ (z₀ + (v + ω ^ (y₁ + 1))) ≤ veblenWith (T α) γ (z₀ + (v + ω ^ (y₂ + 1))) :=
      hnorm.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    have hlt_top_y (y : O) : veblenWith (T α) γ z₀ < veblenWith (T α) γ (z₀ + (v + ω ^ (y + 1))) :=
      (veblenWith_T_normal α γ).strictMono (lt_add_of_pos_right z₀
        (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ z₀ + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ veblenWith (T α) γ (z₀ + (v + ω ^ (x + 1))) := (veblenWith_T_normal α γ).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre (hnorm.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (veblenWith_T_E α γ _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (veblenWith_T_E α γ _) l⟩
    | @vebT α' γ' β' cα' cγ' cβ' _ ihγ' ihβ' =>
      rcases lt_trichotomy α' α with hlt | rfl | hgtα
      · have hγlt : γ' < veblenWith (T α) γ (z₀ + (v + ω ^ t)) := (vebTΩ_left_le α' γ' β').trans_lt hz
        have hβlt : β' < veblenWith (T α) γ (z₀ + (v + ω ^ t)) :=
          (le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz
        obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihγ' hγlt
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ' hβlt
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullQ a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullQ a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullQ a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : γ' < veblenWith (T α) γ (z₀ + (v + ω ^ (y + 1))) := l₁.trans_le (hmono (le_max_left ..))
        have l₂' : β' < veblenWith (T α) γ (z₀ + (v + ω ^ (y + 1))) := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebTΩ, ← veblenWith_T_fix_of_lt hlt l₁']
        exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (veblenWith_T_E α γ _) (hgt y) l₂')
      · rcases lt_trichotomy γ' γ with hltγ | rfl | hgtγ
        · have hβlt : β' < veblenWith (T α') γ (z₀ + (v + ω ^ t)) :=
            (le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz
          obtain ⟨y, hy, hc, l⟩ := ihβ' hβlt
          refine ⟨y, hy, hc, ?_⟩
          rw [vebTΩ, ← veblenWith_veblenWith_of_lt (T_normal α') hltγ (z₀ + (v + ω ^ (y + 1)))]
          exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (veblenWith_T_E α' γ _) (hgt y) l)
        · have hlt2 : Ω + β' < z₀ + v + ω ^ t := by
            rw [add_assoc]; exact (veblenWith_T_normal α' γ').strictMono.lt_iff_lt.mp hz
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.add .top cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, (veblenWith_T_normal α' γ').strictMono l⟩
        · have hfix : veblenWith (T α') γ (vebTΩ α' γ' β') = vebTΩ α' γ' β' :=
            veblenWith_veblenWith_of_lt (T_normal α') hgtγ (Ω + β')
          have hlt2 : vebTΩ α' γ' β' < z₀ + v + ω ^ t := by
            rw [add_assoc]; exact (veblenWith_T_normal α' γ).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.vebT cα' cγ' cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, l.trans_le ((veblenWith_T_normal α' γ).strictMono.id_le _)⟩
      · rcases lt_or_ge γ (vebTΩ α' γ' β') with hγlt | hγge
        · have hfix : veblenWith (T α) γ (vebTΩ α' γ' β') = vebTΩ α' γ' β' :=
            veblenWith_T_fix_of_lt hgtα hγlt
          have hlt2 : vebTΩ α' γ' β' < z₀ + v + ω ^ t := by
            rw [add_assoc]; exact (veblenWith_T_normal α γ).strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.vebT cα' cγ' cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, l.trans_le ((veblenWith_T_normal α γ).strictMono.id_le _)⟩
        · refine ⟨0, p, .zero, ?_⟩
          exact (hγge.trans (left_le_veblenWith (T_normal α) (T_pos α 0) γ z₀)).trans_lt (hlt_top_y 0)
    | @q β' cβ' _ =>
      rcases lt_or_ge α (Q β') with hαlt | hαge
      · rcases lt_or_ge γ (Q β') with hγlt | hγge
        · have hlt2 : Q β' < z₀ + v + ω ^ t := by
            rw [add_assoc]
            exact (veblenWith_T_normal α γ).strictMono.lt_iff_lt.mp (by rwa [Q_fix_veblenWith hαlt hγlt])
          obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.q cβ') p (z₀ + v) hlt2
          rw [add_assoc] at l
          exact ⟨y, hy, hc, l.trans_le ((veblenWith_T_normal α γ).strictMono.id_le _)⟩
        · refine ⟨0, p, .zero, ?_⟩
          exact (hγge.trans (left_le_veblenWith (T_normal α) (T_pos α 0) γ z₀)).trans_lt (hlt_top_y 0)
      · refine ⟨0, p, .zero, ?_⟩
        obtain ⟨w, hw⟩ := veblenWith_T_in_range_T α γ z₀
        exact (hαge.trans (by rw [← hw]; exact T_left_le α w)).trans_lt (hlt_top_y 0)

/-- `Q` satisfies `InterpΦQ Q`. -/
theorem interpΦQ_Q : InterpΦQ Q where
  normal := Q_normal
  interp := by
    intro a z t v e d p hz
    have hgt (y : O) : Ω < Q (v + ω ^ (y + 1)) :=
      Q_gt_Omega_of_pos (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)
    have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) : Q (v + ω ^ (y₁ + 1)) ≤ Q (v + ω ^ (y₂ + 1)) :=
      Q_normal.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hgt 0)⟩
    | top => exact ⟨0, p, .zero, hgt 0⟩
    | @old x hx =>
      rcases lt_or_ge x t with k | k
      · refine ⟨x, k, .old hx, ?_⟩
        calc x < ω ^ (x + 1) := (lt_add_one x).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (x + 1) := le_add_self
          _ ≤ Ω + (v + ω ^ (x + 1)) := le_add_self
          _ ≤ Q (v + ω ^ (x + 1)) := (isNormal_deriv (fun α => T α 0)).strictMono.id_le _
      · obtain ⟨y, u, m⟩ := pre (Q_normal.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, u, .old (u.trans (k.trans_lt hx)), m _ (lt_add_one _)⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
      exact isPrincipal_add_of_E (Q_E _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (Q_E _) l⟩
    | @vebT α' γ' β' _ _ _ ihα' ihγ' ihβ' =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihα' ((vebTΩ_layer_le α' γ' β').trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihγ' ((vebTΩ_left_le α' γ' β').trans_lt hz)
      obtain ⟨y₃, hy₃, h₃, l₃⟩ := ihβ'
        ((le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz)
      let y := max y₁ (max y₂ y₃)
      have hy : y < t := max_lt hy₁ (max_lt hy₂ hy₃)
      have hcy : HullQ a y := by
        rcases le_total y₁ (max y₂ y₃) with h1 | h1
        · change HullQ a (max y₁ (max y₂ y₃)); rw [max_eq_right h1]
          rcases le_total y₂ y₃ with h2 | h2
          · rw [max_eq_right h2]; exact h₃
          · rw [max_eq_left h2]; exact h₂
        · change HullQ a (max y₁ (max y₂ y₃)); rw [max_eq_left h1]; exact h₁
      have l₁' : α' < Q (v + ω ^ (y + 1)) := l₁.trans_le (hmono (le_max_left ..))
      have l₂' : γ' < Q (v + ω ^ (y + 1)) := l₂.trans_le (hmono ((le_max_left y₂ y₃).trans (le_max_right ..)))
      have l₃' : β' < Q (v + ω ^ (y + 1)) := l₃.trans_le (hmono ((le_max_right y₂ y₃).trans (le_max_right ..)))
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebTΩ, ← Q_fix_veblenWith l₁' l₂']
      exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (Q_E _) (hgt y) l₃')
    | @q β' cβ' _ =>
      have hβlt : β' < v + ω ^ t := Q_normal.strictMono.lt_iff_lt.mp hz
      obtain ⟨y, hy, hc, l⟩ := interpolateQ e cβ' p v hβlt
      exact ⟨y, hy, hc, Q_normal.strictMono l⟩

/-- Buchholz-style reflection predicate for `HullQ`. -/
def ReflectQ (a : O) (t : O) : Prop :=
  WellFoundedLT.fix (motive := fun _ => O → Prop) (fun t rec a =>
    E a ∧ ∀ ⦃z⦄ (hz : z < t), HullQ a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ rec z hz b) t a

theorem reflectQ_iff {a t : O} :
    ReflectQ a t ↔ E a ∧ ∀ ⦃z⦄, z < t → HullQ a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectQ b z := by
  unfold ReflectQ
  rw [WellFoundedLT.fix_eq]

theorem ReflectQ.e {a t : O} (h : ReflectQ a t) : E a := (reflectQ_iff.mp h).1

theorem ReflectQ.sub {a t : O} (h : ReflectQ a t) {z : O} (hz : z < t) (c : HullQ a z) {x : O}
    (hx : x < a) : ∃ b, x < b ∧ b < a ∧ ReflectQ b z :=
  (reflectQ_iff.mp h).2 hz c hx

theorem ReflectQ.down {a s t : O} (h : ReflectQ a t) (hst : s ≤ t) : ReflectQ a s :=
  reflectQ_iff.mpr ⟨h.e, fun _ hz c _ hx => h.sub (hz.trans_le hst) c hx⟩

theorem ReflectQ.toReflectV {a t : O} (h : ReflectQ a t) : ReflectV a t := by
  induction t using WellFoundedLT.induction generalizing a with
  | ind t ih =>
    rw [reflectV_iff]
    refine ⟨h.e, fun z hz c x hx => ?_⟩
    obtain ⟨b, xb, ba, rb⟩ := h.sub hz (HullQ.of_hullV c) hx
    exact ⟨b, xb, ba, ih z hz rb⟩

theorem existsCapQ (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ ReflectQ a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, HullQ y.val u → ∃ b, y.val < b ∧ b < z.val ∧ ReflectQ b u := by
      let s := {u | HullQ y.val u ∧ u < t}
      haveI : Countable s := ((smallHullQ y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaSucc (omegaPow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k + 1) j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_, low 0, Ordinal.iSup_lt_omega_one (fun n => (seq n).2), ?_⟩
    rw [reflectQ_iff]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupportQ m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

/-- Collapsing function `psiQ t x` for the transfinite ternary-Veblen + quaternary-`Γ` hull `HullQ`. -/
noncomputable def psiQ (t x : O) : O := sInf {a | x < a ∧ ReflectQ a t}

theorem psiQSpec (t : O) {x : O} (hx : x < Ω) :
    x < psiQ t x ∧ psiQ t x < Ω ∧ ReflectQ (psiQ t x) t := by
  obtain ⟨a, hxa, ha, hra⟩ := existsCapQ t x hx
  have hmem : psiQ t x ∈ {b | x < b ∧ ReflectQ b t} := csInf_mem ⟨a, hxa, hra⟩
  exact ⟨hmem.1, (csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectQ b t} from ⟨hxa, hra⟩)).trans_lt ha, hmem.2⟩

theorem leastQ {a x t : O} (hx : x < a) (hr : ReflectQ a t) : psiQ t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectQ b t} from ⟨hx, hr⟩)

theorem psiV_le_psiQ (t : O) {x : O} (hx : x < Ω) : psiV t x ≤ psiQ t x :=
  leastV (psiQSpec t hx).1 (psiQSpec t hx).2.2.toReflectV

theorem psiQ_mono_left {s t x : O} (h : s ≤ t) (hx : x < Ω) : psiQ s x ≤ psiQ t x :=
  leastQ (psiQSpec t hx).1 ((psiQSpec t hx).2.2.down h)

theorem psiQ_strictMono_of_hull {s t x : O} (hx : x < Ω) (hst : s < t)
    (hs : HullQ (psiQ t x) s) : psiQ s x < psiQ t x := by
  obtain ⟨b, hxb, hba, hrb⟩ := (psiQSpec t hx).2.2.sub hst hs (psiQSpec t hx).1
  exact (leastQ hxb hrb).trans_lt hba

/-- Helper: `α + ω ^ t` is a limit ordinal for `0 < t`. -/
private theorem isSuccLimit_of_pos_add_one {x : O} (hpos : 0 < x)
    (hstep : ∀ γ < x, γ + 1 < x) : IsSuccLimit x := by
  refine ⟨not_isMin_iff.mpr ⟨0, hpos⟩, fun b hcov => ?_⟩
  exact (lt_add_one b).not_ge (hcov.le_of_lt (hstep b hcov.lt))

private theorem isSuccLimit_add_omega0_opow (α : O) {t : O} (ht : 0 < t) :
    IsSuccLimit (α + ω ^ t) := by
  have hlim_pow : IsSuccLimit (ω ^ t) := by
    refine isSuccLimit_of_pos_add_one (opow_pos t omega0_pos) fun γ hγ => ?_
    obtain ⟨w, hw, hm⟩ := pre (isNormal_opow one_lt_omega0) ht hγ
    have h1 : γ < ω ^ (w + 1) := hm (w + 1) (lt_add_one w)
    have h2 : γ + 1 < ω ^ (w + 1) := by
      have hpos : (0 : O) < w + 1 := zero_lt_one.trans_le le_add_self
      have h1lt : (1 : O) < ω ^ (w + 1) := by
        calc (1 : O) = ω ^ (0 : O) := (opow_zero ω).symm
          _ < ω ^ (w + 1) := (isNormal_opow one_lt_omega0).strictMono hpos
      exact isPrincipal_add_omega0_opow (w + 1) h1 h1lt
    exact h2.trans_le (opow_le_opow_right omega0_pos (add_one_le_of_lt hw))
  refine isSuccLimit_of_pos_add_one (lt_add_of_pos_right α hlim_pow.pos |>.trans_le' (zero_le (a := α))) fun γ hγ => ?_
  rcases lt_or_ge γ α with hlt | hge
  · exact (add_one_le_of_lt hlt).trans_lt (lt_add_of_pos_right α hlim_pow.pos)
  · have hsub : γ - α < ω ^ t :=
      (add_lt_add_iff_left α).mp (by rwa [Ordinal.add_sub_cancel_of_le hge])
    have hsucc : (γ - α) + 1 < ω ^ t := hlim_pow.add_one_lt hsub
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le hge] using
      (add_lt_add_iff_left α).mpr hsucc

/-- Interpolation for `nextVebWith α (γ₀ + ω ^ t) β` with respect to `HullQ`. -/
theorem interpNextVebWithQ (α : O) {a z t γ₀ β : O} (e : E a) (d : HullQ a z)
    (ht : 0 < t) (hβ : Ω ≤ β) (hz : z < nextVebWith α (γ₀ + ω ^ t) β) :
    ∃ y < t, HullQ a y ∧ z < nextVebWith α (γ₀ + ω ^ (y + 1)) β := by
  have hlim_t : IsSuccLimit (γ₀ + ω ^ t) := isSuccLimit_add_omega0_opow γ₀ ht
  have hlim_y (y : O) : IsSuccLimit (γ₀ + ω ^ (y + 1)) :=
    isSuccLimit_add_omega0_opow γ₀ (zero_lt_one.trans_le le_add_self)
  have hΩ_lt (y : O) : Ω < nextVebWith α (γ₀ + ω ^ (y + 1)) β :=
    hβ.trans_lt (lt_nextVebWith α _ β)
  have hE (y : O) : E (nextVebWith α (γ₀ + ω ^ (y + 1)) β) :=
    nextVebWith_E (hlim_y y).pos
  have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
      nextVebWith α (γ₀ + ω ^ (y₁ + 1)) β ≤ nextVebWith α (γ₀ + ω ^ (y₂ + 1)) β :=
    nextVebWith_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) β
  have hlt_of_lt_idx {y γ : O} (hγ : γ < γ₀ + ω ^ (y + 1)) :
      γ < nextVebWith α (γ₀ + ω ^ (y + 1)) β := by
    have hγ1 : γ + 1 < γ₀ + ω ^ (y + 1) := (hlim_y y).add_one_lt hγ
    calc γ < γ + 1 := lt_add_one γ
      _ ≤ veblenWith (T α) (γ + 1) 0 := (veblenWith_T_diag_normal α).strictMono.id_le _
      _ ≤ veblenWith (T α) (γ + 1) (nextVebWith α (γ₀ + ω ^ (y + 1)) β) :=
          (veblenWith_T_normal α _).monotone (zero_le (a := _))
      _ = nextVebWith α (γ₀ + ω ^ (y + 1)) β := veblenWith_nextVebWith hγ1
  have hT_fix (y : O) : T α (nextVebWith α (γ₀ + ω ^ (y + 1)) β) =
      nextVebWith α (γ₀ + ω ^ (y + 1)) β := by
    simpa [veblenWith_zero] using veblenWith_nextVebWith (α := α) (β := β) (hlim_y y).pos
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, hlt_of_lt_idx ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ γ₀ + ω ^ (u + 1) := le_add_self
    · have hz' := hz.trans_le (nextVebWith_le_iSup_of_limit hlim_t.pos (fun _ h => hlim_t.add_one_lt h) β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right γ₀).comp (isNormal_opow one_lt_omega0)) ht hγ
      have hγ' : γ < γ₀ + ω ^ (y + 1) := hm (y + 1) (lt_add_one y)
      refine ⟨y, hy, .old (hy.trans (k.trans_lt hu)), ?_⟩
      calc u < veblenWith (T α) γ (β + 1) := hltγ
        _ ≤ veblenWith (T α) γ (nextVebWith α (γ₀ + ω ^ (y + 1)) β) :=
            (veblenWith_T_normal α γ).monotone (add_one_le_nextVebWith α _ β)
        _ = nextVebWith α (γ₀ + ω ^ (y + 1)) β := veblenWith_nextVebWith hγ'
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @vebT α' γ' β' cα' cγ' cβ' _ ihγ' ihβ' =>
    rcases lt_trichotomy α' α with hltα | rfl | hgtα
    · obtain ⟨y₁, hy₁, h₁, l₁⟩ := ihγ' ((vebTΩ_left_le α' γ' β').trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ'
        ((le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz)
      let y := max y₁ y₂
      have hy : y < t := max_lt hy₁ hy₂
      have hcy : HullQ a y := by
        rcases le_total y₁ y₂ with h | h
        · change HullQ a (max y₁ y₂); rw [max_eq_right h]; exact h₂
        · change HullQ a (max y₁ y₂); rw [max_eq_left h]; exact h₁
      have l₁' : γ' < nextVebWith α (γ₀ + ω ^ (y + 1)) β := l₁.trans_le (hmono (le_max_left ..))
      have l₂' : β' < nextVebWith α (γ₀ + ω ^ (y + 1)) β := l₂.trans_le (hmono (le_max_right ..))
      have hfix : veblenWith (T α') γ' (nextVebWith α (γ₀ + ω ^ (y + 1)) β) =
          nextVebWith α (γ₀ + ω ^ (y + 1)) β := by
        rw [← hT_fix y] at l₁' ⊢
        exact T_fix_veblenWith_of_lt hltα l₁'
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebTΩ, ← hfix]
      exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
    · rcases lt_or_ge γ' (γ₀ + ω ^ t) with hltγ | hgeγ
      · obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateQ e cγ' ht γ₀ hltγ
        obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihβ'
          ((le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz)
        let y := max y₁ y₂
        have hy : y < t := max_lt hy₁ hy₂
        have hcy : HullQ a y := by
          rcases le_total y₁ y₂ with h | h
          · change HullQ a (max y₁ y₂); rw [max_eq_right h]; exact h₂
          · change HullQ a (max y₁ y₂); rw [max_eq_left h]; exact h₁
        have l₁' : γ' < γ₀ + ω ^ (y + 1) :=
          l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
        have l₂' : β' < nextVebWith α' (γ₀ + ω ^ (y + 1)) β := l₂.trans_le (hmono (le_max_right ..))
        refine ⟨y, hy, hcy, ?_⟩
        rw [vebTΩ, ← veblenWith_nextVebWith l₁']
        exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₂')
      · refine ⟨0, ht, .zero, ?_⟩
        have hle : vebTΩ α' γ' β' ≤ β := by
          by_contra! hgt
          have hfix : ∀ ξ < γ₀ + ω ^ t, veblenWith (T α') ξ (vebTΩ α' γ' β') = vebTΩ α' γ' β' :=
            fun ξ hξ => veblenWith_veblenWith_of_lt (T_normal α') (hξ.trans_le hgeγ) _
          exact hz.not_ge (nextVebWith_le_of_fix (add_one_le_of_lt hgt) hfix)
        exact hle.trans_lt (lt_nextVebWith α' _ β)
    · rcases lt_or_ge (vebTΩ α' γ' β') (γ₀ + ω ^ t) with hlt | hge
      · obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.vebT cα' cγ' cβ') ht γ₀ hlt
        exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
      · refine ⟨0, ht, .zero, ?_⟩
        have hle : vebTΩ α' γ' β' ≤ β := by
          by_contra! hgt
          have hfix : ∀ ξ < γ₀ + ω ^ t, veblenWith (T α) ξ (vebTΩ α' γ' β') = vebTΩ α' γ' β' :=
            fun ξ hξ => veblenWith_T_fix_of_lt hgtα (hξ.trans_le hge)
          exact hz.not_ge (nextVebWith_le_of_fix (add_one_le_of_lt hgt) hfix)
        exact hle.trans_lt (lt_nextVebWith α _ β)
  | @q β' cβ' _ =>
    rcases lt_or_ge α (Q β') with hαlt | hαge
    · rcases lt_or_ge (Q β') (γ₀ + ω ^ t) with hlt | hge
      · obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.q cβ') ht γ₀ hlt
        exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
      · refine ⟨0, ht, .zero, ?_⟩
        have hle : Q β' ≤ β := by
          by_contra! hgt
          have hfix : ∀ ξ < γ₀ + ω ^ t, veblenWith (T α) ξ (Q β') = Q β' :=
            fun ξ hξ => Q_fix_veblenWith hαlt (hξ.trans_le hge)
          exact hz.not_ge (nextVebWith_le_of_fix (add_one_le_of_lt hgt) hfix)
        exact hle.trans_lt (lt_nextVebWith α _ β)
    · refine ⟨0, ht, .zero, ?_⟩
      calc Q β' ≤ α := hαge
        _ ≤ T α 0 := T_left_le α 0
        _ < T α (nextVebWith α (γ₀ + ω ^ (0 + 1)) β) :=
            (T_normal α).strictMono ((omega_pos 1).trans (hΩ_lt 0))
        _ = nextVebWith α (γ₀ + ω ^ (0 + 1)) β := hT_fix 0

/-- Interpolation for `nextT (α₀ + ω ^ t) β` with respect to `HullQ`. -/
theorem interpNextTQ {a z t α₀ β : O} (e : E a) (d : HullQ a z)
    (ht : 0 < t) (hβ : Ω ≤ β) (hz : z < nextT (α₀ + ω ^ t) β) :
    ∃ y < t, HullQ a y ∧ z < nextT (α₀ + ω ^ (y + 1)) β := by
  have hlim_t : IsSuccLimit (α₀ + ω ^ t) := isSuccLimit_add_omega0_opow α₀ ht
  have hlim_y (y : O) : IsSuccLimit (α₀ + ω ^ (y + 1)) :=
    isSuccLimit_add_omega0_opow α₀ (zero_lt_one.trans_le le_add_self)
  have hΩ_lt (y : O) : Ω < nextT (α₀ + ω ^ (y + 1)) β :=
    hβ.trans_lt (lt_nextT _ β)
  have hE (y : O) : E (nextT (α₀ + ω ^ (y + 1)) β) := nextT_E _ β
  have hmono {y₁ y₂ : O} (h : y₁ ≤ y₂) :
      nextT (α₀ + ω ^ (y₁ + 1)) β ≤ nextT (α₀ + ω ^ (y₂ + 1)) β :=
    nextT_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) β
  have hlt_of_lt_idx {y γ : O} (hγ : γ < α₀ + ω ^ (y + 1)) :
      γ < nextT (α₀ + ω ^ (y + 1)) β := by
    have hγ1 : γ + 1 < α₀ + ω ^ (y + 1) := (hlim_y y).add_one_lt hγ
    calc γ < γ + 1 := lt_add_one γ
      _ ≤ T (γ + 1) 0 := T_left_le (γ + 1) 0
      _ ≤ T (γ + 1) (nextT (α₀ + ω ^ (y + 1)) β) := (T_normal _).monotone (zero_le (a := _))
      _ = nextT (α₀ + ω ^ (y + 1)) β := T_fix_of_lt hγ1 _
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, hlt_of_lt_idx ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ α₀ + ω ^ (u + 1) := le_add_self
    · have hz' := hz.trans_le (nextT_limit_le_iSup hlim_t β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α₀).comp (isNormal_opow one_lt_omega0)) ht hγ
      have hγ' : γ < α₀ + ω ^ (y + 1) := hm (y + 1) (lt_add_one y)
      exact ⟨y, hy, .old (hy.trans (k.trans_lt hu)), hltγ.trans_le (nextT_mono_left hγ'.le β)⟩
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, by rcases le_total y₁ y₂ with h | h; rw [max_eq_right h]; exact h₂; rw [max_eq_left h]; exact h₁, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @vebT α' γ' β' cα' cγ' cβ' _ ihγ' ihβ' =>
    rcases lt_or_ge α' (α₀ + ω ^ t) with hltα | hgeα
    · obtain ⟨y₁, hy₁, h₁, l₁⟩ := interpolateQ e cα' ht α₀ hltα
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := ihγ' ((vebTΩ_left_le α' γ' β').trans_lt hz)
      obtain ⟨y₃, hy₃, h₃, l₃⟩ := ihβ'
        ((le_add_self.trans ((veblenWith_T_normal α' γ').strictMono.id_le _)).trans_lt hz)
      let y := max y₁ (max y₂ y₃)
      have hy : y < t := max_lt hy₁ (max_lt hy₂ hy₃)
      have hcy : HullQ a y := by
        rcases le_total y₁ (max y₂ y₃) with h1 | h1
        · change HullQ a (max y₁ (max y₂ y₃)); rw [max_eq_right h1]
          rcases le_total y₂ y₃ with h2 | h2
          · rw [max_eq_right h2]; exact h₃
          · rw [max_eq_left h2]; exact h₂
        · change HullQ a (max y₁ (max y₂ y₃)); rw [max_eq_left h1]; exact h₁
      have l₁' : α' < α₀ + ω ^ (y + 1) :=
        l₁.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add (le_max_left ..) le_rfl)))
      have l₂' : γ' < nextT (α₀ + ω ^ (y + 1)) β := l₂.trans_le (hmono ((le_max_left y₂ y₃).trans (le_max_right ..)))
      have l₃' : β' < nextT (α₀ + ω ^ (y + 1)) β := l₃.trans_le (hmono ((le_max_right y₂ y₃).trans (le_max_right ..)))
      have hfix : veblenWith (T α') γ' (nextT (α₀ + ω ^ (y + 1)) β) = nextT (α₀ + ω ^ (y + 1)) β :=
        T_fix_veblenWith_of_lt l₁' l₂'
      refine ⟨y, hy, hcy, ?_⟩
      rw [vebTΩ, ← hfix]
      exact (veblenWith_T_normal α' γ').strictMono (isPrincipal_add_of_E (hE y) (hΩ_lt y) l₃')
    · refine ⟨0, ht, .zero, ?_⟩
      have hle : vebTΩ α' γ' β' ≤ β := by
        by_contra! hgt
        have hfix : ∀ ξ < α₀ + ω ^ t, T ξ (vebTΩ α' γ' β') = vebTΩ α' γ' β' := by
          intro ξ hξ
          obtain ⟨w, hw⟩ := veblenWith_T_in_range_T α' γ' (Ω + β')
          rw [vebTΩ, ← hw]; exact T_fix_of_lt (hξ.trans_le hgeα) w
        have hmem : vebTΩ α' γ' β' ∈ Set.range (T (α₀ + ω ^ t)) := by
          rw [range_T_limit hlim_t]; exact hfix
        obtain ⟨w, hw⟩ := hmem
        rw [← hw] at hgt hz
        exact hz.not_ge (nextT_le_of_mem_range hgt)
      exact hle.trans_lt (lt_nextT _ β)
  | @q β' cβ' _ =>
    rcases lt_or_ge (Q β') (α₀ + ω ^ t) with hlt | hge
    · obtain ⟨y, hy, hc, l⟩ := interpolateQ e (.q cβ') ht α₀ hlt
      exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
    · refine ⟨0, ht, .zero, ?_⟩
      have hle : Q β' ≤ β := by
        by_contra! hgt
        have hfix : ∀ ξ < α₀ + ω ^ t, T ξ (Q β') = Q β' :=
          fun ξ hξ => Q_fix_T (hξ.trans_le hge)
        have hmem : Q β' ∈ Set.range (T (α₀ + ω ^ t)) := by
          rw [range_T_limit hlim_t]; exact hfix
        obtain ⟨w, hw⟩ := hmem
        rw [← hw] at hgt hz
        exact hz.not_ge (nextT_le_of_mem_range hgt)
      exact hle.trans_lt (lt_nextT _ β)

/-! ### Section 3: Universal `HullQ`-based `TestQ` / `SchemeQ` / `StrongAllQ` semantics -/

structure TestQ (α : Type) where
  r : Rel α
  refl : ∀ x a, r x a a
  R : Check α
  join : ∀ ⦃p t P⦄, (∃ b ≤ p, ∃ u, Part r R P b u) →
    (∀ a, E a → p < a → ∀ z < t, HullQ a z →
      ∃ q < a, ∃ w, z < w ∧ Part r R P q w) → R p t P

theorem TestQ.project (A : TestQ α) {p t : O} {P Q : Fam α} (d : A.R p t P)
    (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ u, P u ∧ A.r x u v) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, s⟩ (fun _ _ l _ hz _ => ⟨p, l, t, hz, P, d, s⟩)

theorem TestQ.weaken (A : TestQ α) {p q s t : O} {P : Fam α} (d : A.R p t P)
    (pq : p ≤ q) (st : s ≤ t) : A.R q s P :=
  A.join ⟨p, pq, t, P, d, fun _ _ _ h => ⟨_, h, A.refl _ _⟩⟩
    (fun _ _ l _ hz _ => ⟨p, pq.trans_lt l, t, hz.trans_le st, P, d, fun _ _ _ h => ⟨_, h, A.refl _ _⟩⟩)

def LiftQ (A : TestQ α) (op : α → β → α) : Check β :=
  fun p t G => ∀ ⦃q v P⦄, p ≤ q → A.R q v P → A.R q (bill v t) (pair op P G)

def promoteQ (A : TestQ α) (op : α → β → α) (r : Rel β) (refl : ∀ x a, r x a a)
    (mo : ∀ {x u v}, r x u v → ∀ a, A.r x (op a u) (op a v)) : TestQ β where
  r := r
  refl := refl
  R := LiftQ A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part r (LiftQ A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolateQ e c k v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, bill v w, m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))), sub s (le_max_left ..) (le_max_right ..)⟩

def BaseQ : Check F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → ReflectQ a t

def groundQ : TestQ F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := BaseQ
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) BaseQ G q w) :
        ReflectQ a w := by
      obtain ⟨J, j, k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [reflectQ_iff]; refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa z hz f
    obtain ⟨b, h, k, r⟩ := (close qa v).sub j f l
    exact ⟨b, h, k, r⟩

def bodiesQ : TestQ B := promoteQ groundQ (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem throughQ {x v w} (h : Branch x v w) (b : B) : bodiesQ.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem viaQ {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

theorem rollQ (A : TestQ α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step hr, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_, hh g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (t + w * ((2 ^ n : ℕ) : O)) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, le⟩ := sel hx hv n
    exact ⟨_, hh g hg b hb, le⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro _ _ qa z hz _
  obtain ⟨j, hj⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p, qa, _, hj, sub j⟩

theorem riseQ (A : TestQ α) (op : α → β → α) (s : β → β)
    (lim : ∀ x a b n, A.r x (dy (fun u => op u b) a n) (op a (s b)))
    {p t : O} {L : Fam β} (d : LiftQ A op p t L) :
    LiftQ A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [bill, opow_add_one]
  exact rollQ A op r (opow_pos t omega0_pos)
    (fun h => d pq h)
    (by rintro _ _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n; exact ⟨g, hg, b, hb, lim _ g b n⟩)

structure SchemeQ (A : TestQ α) (op : α → S → α) : Prop where
  trans : ∀ {x a b c}, A.r x a b → A.r x b c → A.r x a c
  lim : ∀ x a f n, A.r x (op a (f n)) (op a (.lim f))
  suc : ∀ x a y n, A.r x (dy (fun u => op u y) a n) (op a (.s y))
  zero : ∀ ⦃p t P⦄, A.R p t P → A.R p (t + 1) (pair op P (· = .z))

private theorem nodesQ {A : TestQ α} {op : α → S → α} (m : SchemeQ A op) (i : O)
    {p t : O} {P : Fam α} (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing t P with
  | zero =>
    rw [opow_zero]
    apply A.project (m.zero d)
    rintro x _ _ ⟨g, hg, y, _, rfl⟩
    have h : ∀ v, A.r x (op g .z) (op g v) := by
      intro v
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine rollQ A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y, lt_add_one_iff.mp k, m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w, hw, r⟩ := hv b bh
      exact ⟨w, hw, m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y, hy, b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonalQ {A : TestQ α} {op : α → S → α} (m : SchemeQ A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesQ m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y, hy, f, b⟩ := interpolateQ e c (omega_pos 1) t hz
  have ya := plus e (oldHullQ e f hy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

private theorem orbitQ {G : Fam F} (d : BaseQ p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ ReflectQ (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest, ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest, ht] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, _, h.le, ?_⟩
  simpa only [v, dy, Function.iterate_succ_apply'] using bound (2 ^ n + 1)

private theorem groveQ : SchemeQ groundQ forest := by
  refine ⟨fun l h => le_trans l h, ?_, ?_, ?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest, ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change BaseQ p (t + 1) _
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx; exact (orbitQ d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ ReflectQ b t := by
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, b⟩ := c _ (max_lt pa h)
    obtain ⟨l, r⟩ := orbitQ d hg ((le_max_left ..).trans hx)
    exact ⟨_, b, ((le_max_right ..).trans hx).trans_lt l, r⟩
  rw [reflectQ_iff]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y, hy, m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b, ba, yb, r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b, k, m, r⟩ := co x l
  exact ⟨b, m, k, r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRankQ : bodiesQ.R 0 Ω (one delta) := by
  change LiftQ groundQ (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonalQ groveQ r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, groundQ.refl ..⟩

private theorem stemsQ : SchemeQ bodiesQ body := by
  refine ⟨fun l h g => le_trans (l g) (h g), ?_, ?_, ?_⟩
  · intro x g v n b; rw [body.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body, ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := riseQ groundQ (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body, ht]; exact Ordinal.le_iSup _ n) d
  apply bodiesQ.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, bodiesQ.refl _ _⟩

def stageQ0 : TestQ D := promoteQ bodiesQ copy Branch (fun _ _ => .same _) throughQ

structure IsBaseQ (A : TestQ D) : Prop where
  rel : A.r = Branch
  zero : A.R 0 Ω (one .z)
  succ : ∀ {p t P}, A.R p t P → A.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b)

theorem stageQ0_isBaseQ : IsBaseQ stageQ0 where
  rel := rfl
  zero := by
    change LiftQ bodiesQ copy _ _ _
    intro p v G _ r
    apply diagonalQ stemsQ r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, fun b => by rw [copy]⟩
  succ := fun d => riseQ bodiesQ copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d

def towerQ (A : TestQ D) (hrel : A.r = Branch) : ℕ → {B : TestQ D // B.r = Branch}
  | 0 => ⟨A, hrel⟩
  | n + 1 => ⟨promoteQ (towerQ A hrel n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(towerQ A hrel n).2]; exact viaQ h u), rfl⟩

private theorem hangingQ (A : TestQ D) (hA : IsBaseQ A) (n : ℕ) :
    SchemeQ (towerQ A hA.rel n).1 hang := by
  constructor
  · rw [(towerQ A hA.rel n).2]; exact fun a b => chain a b
  · rw [(towerQ A hA.rel n).2]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [(towerQ A hA.rel n).2]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (towerQ A hA.rel n).1.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact hA.succ d
    | succ n =>
      exact riseQ (towerQ A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerQ A hA.rel n).2, request]; exact .lim (n := k) (.same _)) d
  apply (towerQ A hA.rel n).1.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (towerQ A hA.rel n).1.refl ..⟩

def StrongAllQ (t : O) (u : D) : Prop :=
  ∀ (A : TestQ D) (hA : IsBaseQ A) (n : ℕ), (towerQ A hA.rel n).1.R 0 t (one u)

theorem startAllQ : StrongAllQ Ω .z := by
  intro A hA n
  cases n with
  | zero => exact hA.zero
  | succ n =>
    change LiftQ (towerQ A hA.rel n).1 request _ _ _
    intro p v G _ r
    apply diagonalQ (hangingQ A hA n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    rw [(towerQ A hA.rel n).2, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem runRankQ {t : O} {u : D} (d : StrongAllQ t u) : BaseQ 0 t (one (run u)) := by
  have k : BaseQ 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [reflectQ_iff]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : LiftQ bodiesQ copy 0 t (one u) := d stageQ0 stageQ0_isBaseQ 0
  have b : LiftQ groundQ (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRankQ
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply groundQ.project (groundQ.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

theorem strongAllQ_to_reflectQ {t : O} {u : D} (d : StrongAllQ t u) :
    ReflectQ (ht (run (send u (.s .z)) .z)) t :=
  (runRankQ d).2 (by simpa [ht] using grows (send u (.s .z)) .z) (closed u .z .z 0)

theorem strongAllQ_to_psiQ {t : O} {u : D} (d : StrongAllQ t u) :
    psiQ t 0 ≤ ht (run (send u (.s .z)) .z) :=
  leastQ (by simpa [ht] using grows (send u (.s .z)) .z) (strongAllQ_to_reflectQ d)

theorem strongAllQ_dy_nu_mu_to_gain2 {t : O} {n : ℕ} (d : StrongAllQ t (dy nu mu n seed .z)) :
    psiQ t 0 ≤ BOCutSeries.gain 2 := by
  calc psiQ t 0 ≤ ht (run (send (dy nu mu n seed .z) (.s .z)) .z) := strongAllQ_to_psiQ d
    _ ≤ ht (run O15Gain2.inner .z) := projectRunV (branch_send_dy_nu_mu_inner n .z)
    _ ≤ O9Gain2.mass (ht (run O15Gain2.inner .z)) := O9Gain2.massStrict.id_le _
    _ = BOCutSeries.gain 2 := O15Gain2.blockExact.symm

def StrongAllFamQ (p t : O) (G : Fam D) : Prop :=
  ∀ (A : TestQ D) (hA : IsBaseQ A) (n : ℕ), (towerQ A hA.rel n).1.R p t G

def univDQ : TestQ D where
  r := Branch
  refl := fun _ _ => .same _
  R := StrongAllFamQ
  join := by
    intro p t P first co A hA n
    have liftPart {b w} (h : Part Branch StrongAllFamQ P b w) :
        Part (towerQ A hA.rel n).1.r (towerQ A hA.rel n).1.R P b w := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨L, l A hA n, ?_⟩
      rw [(towerQ A hA.rel n).2]; exact s
    obtain ⟨b, bp, w, h⟩ := first
    refine (towerQ A hA.rel n).1.join ⟨b, bp, w, liftPart h⟩ ?_
    intro a e pa z hz c
    obtain ⟨q, qa, w', j, s⟩ := co a e pa z hz c
    exact ⟨q, qa, w', j, liftPart s⟩

theorem univDQ_to_base {p t : O} {G : Fam D} (d : univDQ.R p t G) (A : TestQ D) (hA : IsBaseQ A) :
    A.R p t G := d A hA 0

theorem strongAllQ_iff_univDQ {t : O} {u : D} : StrongAllQ t u ↔ univDQ.R 0 t (one u) := Iff.rfl

def woodTestQ (Φ : O → O) (hΦ : InterpΦQ Φ) : TestQ U where
  r := woodRel
  refl := fun _ _ _ => .same _
  R := fun p t L =>
    ∀ ⦃q β G⦄, p ≤ q → univDQ.R q (Φ β) G →
      univDQ.R q (Φ (bill β t)) (pair (fun v u => u v) G L)
  join := by
    intro p t P first co q β G pq d
    have sub {b w} (h : Part woodRel (fun p t L => ∀ ⦃q β G⦄, p ≤ q → univDQ.R q (Φ β) G →
        univDQ.R q (Φ (bill β t)) (pair (fun v u => u v) G L)) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part univDQ.r univDQ.R (pair (fun v u => u v) G P) c (Φ (bill β w)) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (univDQ.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univDQ.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (hΦ.normal.monotone (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u))))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := hΦ.interp e c k hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, Φ (bill β w), m.trans_le (hΦ.normal.monotone (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j)))), sub s (le_max_left ..) (le_max_right ..)⟩

theorem woodSchemeQ (Φ : O → O) (hΦ : InterpΦQ Φ) : SchemeQ (woodTestQ Φ hΦ) wood where
  trans := fun h₁ h₂ v => chain (h₁ v) (h₂ v)
  lim := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P d q β G pq r
    have aux (j : ℕ) : ∃ H, univDQ.R q (Φ (β + ω ^ t * (j : O))) H ∧
        ∀ g, G g → ∀ u, P u → H (u^[j] g) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨G, r, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d pq hr, fun g hg u hu => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh g hg u hu, u, hu, rfl⟩
    have sub (n : ℕ) : Part univDQ.r univDQ.R
        (pair (fun v u => u v) G (pair wood P (· = .z))) q (Φ (β + ω ^ t * ((2 ^ n : ℕ) : O))) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨H, hr, ?_⟩
      rintro x _ _ ⟨g, hg, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨_, hh g hg u hu, ?_⟩
      rw [wood]; exact .lim (n := n) (.same _)
    rw [bill, opow_add_one]
    refine univDQ.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨j, hj⟩ := dyCof (hΦ.normal.comp ((isNormal_add_right β).comp
      (isNormal_mul_right (opow_pos t omega0_pos)))) hz
    exact ⟨q, qa, _, hj, sub j⟩

def queryTestQ (Φ : O → O) (hΦ : InterpΦQ Φ) : TestQ D :=
  promoteQ (woodTestQ Φ hΦ) query Branch (fun _ _ => .same _) (fun h u => query_branch_mono h u)

theorem queryTestQ_isBaseQ (Φ : O → O) (hΦ : InterpΦQ Φ) : IsBaseQ (queryTestQ Φ hΦ) where
  rel := rfl
  zero := by
    change LiftQ (woodTestQ Φ hΦ) query _ _ _
    intro p v G _ r
    apply diagonalQ (woodSchemeQ Φ hΦ) r
    rintro x _ _ ⟨u, hu, _, rfl, rfl⟩
    refine ⟨u, hu, fun w => ?_⟩
    rw [query]; exact .ask (.same _)
  succ := fun d => riseQ (woodTestQ Φ hΦ) query D.s (fun _ _ _ n _ => by
    rw [query]; exact .lim (n := n) (.same _)) d

theorem mu_step_woodTestQ {Φ : O → O} (hΦ : InterpΦQ Φ) (hΦE : ∀ β, E (Φ β))
    {p q β : O} {L : Fam U} {G : Fam D} (pq : p ≤ q)
    (hu : (woodTestQ Φ hΦ).R p 0 L) (hg : univDQ.R q (Φ β) G) :
    univDQ.R q (Φ (β + Φ β)) (pair (fun v u => mu u v) G L) := by
  have hq : LiftQ (woodTestQ Φ hΦ) query q (Φ β) G :=
    univDQ_to_base hg (queryTestQ Φ hΦ) (queryTestQ_isBaseQ Φ hΦ)
  have hqu : (woodTestQ Φ hΦ).R q (bill 0 (Φ β)) (pair query L G) :=
    hq le_rfl ((woodTestQ Φ hΦ).weaken hu pq le_rfl)
  have hbill : bill 0 (Φ β) = Φ β := by rw [bill, zero_add, hΦE β]
  rw [hbill] at hqu
  have hres := hqu le_rfl hg
  have hbill2 : bill β (Φ β) = β + Φ β := by rw [bill, hΦE β]
  rw [hbill2] at hres
  apply univDQ.project hres
  rintro x _ _ ⟨v, hv, u, huL, rfl⟩
  exact ⟨mu u v, ⟨v, hv, query u v, ⟨u, huL, v, hv, rfl⟩, rfl⟩, .same _⟩

theorem woodTestQ_id_seed : (woodTestQ id interpΦQ_id).R 0 0 (one seed) := by
  intro q β G _ d
  rw [bill, opow_zero, id_eq]
  have hreq : univDQ.R q (bill β β) (pair request G G) := by
    intro A hA n
    exact d A hA (n + 1) le_rfl (d A hA n)
  have hle : β + 1 ≤ bill β β :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos β omega0_pos))
  apply univDQ.project (univDQ.weaken hreq le_rfl hle)
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨request v v, ⟨v, hv, v, hv, rfl⟩, ?_⟩
  change Branch x (request v v) (send v .z)
  rw [send]; exact .ask (.same _)

theorem mu_seed_stepQ {q β : O} {G : Fam D} (d : univDQ.R q β G) :
    univDQ.R q (β + ω ^ (ω ^ β)) (pair (fun v u => mu u v) G (one seed)) := by
  have hq : LiftQ (woodTestQ id interpΦQ_id) query q β G :=
    univDQ_to_base d (queryTestQ id interpΦQ_id) (queryTestQ_isBaseQ id interpΦQ_id)
  have hqu := hq le_rfl ((woodTestQ id interpΦQ_id).weaken woodTestQ_id_seed (zero_le (a := q)) le_rfl)
  rw [bill, zero_add] at hqu
  have hres := hqu le_rfl d
  rw [bill, id_eq] at hres
  apply univDQ.project hres
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  exact ⟨mu seed v, ⟨v, hv, query seed v, ⟨seed, rfl, v, hv, rfl⟩, rfl⟩, .same _⟩

/-! ### Section 4: Uniform Single-Operator Ternary Layer Boost (`C_iter 4`) -/

private theorem exists_veblenWith_T_eq_of_fix {α γ x : O} (hγ : 0 < γ)
    (hfix : ∀ ξ < γ, veblenWith (T α) ξ x = x) : ∃ z, veblenWith (T α) γ z = x := by
  rw [veblenWith_of_ne_zero (T α) hγ.ne']
  let f : Set.Iio γ → O → O := fun ξ => veblenWith (T α) ξ.1
  let S : Set O := {z | x ≤ derivFamily f z}
  have hnorm : IsNormal (derivFamily f) := isNormal_derivFamily f
  have hneS : S.Nonempty := ⟨x, hnorm.strictMono.id_le x⟩
  have hmem : x ≤ derivFamily f (sInf S) := csInf_mem hneS
  refine ⟨sInf S, le_antisymm ?_ hmem⟩
  generalize hz : sInf S = z
  rw [hz] at hmem
  by_contra! hlt
  induction z using Ordinal.limitRecOn with
  | zero =>
    rw [derivFamily_zero] at hlt
    have hle : Ordinal.nfpFamily f 0 ≤ x := Ordinal.nfpFamily_le fun l => by
      induction l with
      | nil => exact zero_le (a := x)
      | cons ξ l ihl =>
        simp only [List.foldr_cons]
        exact ((veblenWith_T_normal α ξ.1).monotone ihl).trans_eq (hfix ξ.1 ξ.2)
    exact hlt.not_ge hle
  | add_one z' _ =>
    have hlt' : derivFamily f z' < x := by
      by_contra! hge
      have hle' : sInf S ≤ z' := csInf_le (OrderBot.bddBelow S) hge
      rw [hz] at hle'
      exact (lt_add_one z').not_ge hle'
    rw [derivFamily_add_one] at hlt
    have hle : Ordinal.nfpFamily f (derivFamily f z' + 1) ≤ x := Ordinal.nfpFamily_le fun l => by
      induction l with
      | nil => exact add_one_le_of_lt hlt'
      | cons ξ l ihl =>
        simp only [List.foldr_cons]
        exact ((veblenWith_T_normal α ξ.1).monotone ihl).trans_eq (hfix ξ.1 ξ.2)
    exact hlt.not_ge hle
  | limit z' hlimz _ =>
    have hle' : derivFamily f z' ≤ x := by
      rw [hnorm.apply_of_isSuccLimit hlimz]
      exact Ordinal.iSup_le fun ⟨w, hw⟩ => by
        by_contra! hgt
        have hle_w : sInf S ≤ w := csInf_le (OrderBot.bddBelow S) hgt.le
        rw [hz] at hle_w
        exact hw.not_ge hle_w
    exact hlt.not_ge hle'

/-- Uniform `nextVebWith α`-advancing property on `U = D → D`. -/
def nextVebWoodQ (α γ p : O) (L : Fam U) : Prop :=
  ∀ ⦃q β G⦄, p ≤ q → Ω ≤ β → univDQ.R q β G →
    univDQ.R q (nextVebWith α γ β) (pair (fun v u => u v) G L)

/-- Test on `C = U → U` for advancing the `nextVebWith α` index. -/
def nextVebTestQ (α : O) : TestQ C where
  r := barkRel
  refl := fun _ _ _ _ => .same _
  R := fun p t K =>
    ∀ ⦃q γ L⦄, p ≤ q → 0 < γ → nextVebWoodQ α γ q L →
      nextVebWoodQ α (bill γ t) q (pair (fun u c => c u) L K)
  join := by
    intro p t K first co q γ L pq hγ hL q' β G qq' hβ hg
    have sub {b w} (h : Part barkRel (fun p t K => ∀ ⦃q γ L⦄, p ≤ q → 0 < γ → nextVebWoodQ α γ q L →
        nextVebWoodQ α (bill γ t) q (pair (fun u c => c u) L K)) K b w) {c} (bc : b ≤ c) (qc : q' ≤ c) :
        Part univDQ.r univDQ.R
          (pair (fun v u => u v) G (pair (fun u c => c u) L K)) c (nextVebWith α (bill γ w) β) := by
      obtain ⟨J, hj, hs⟩ := h
      have hL' : nextVebWoodQ α γ c L := fun q'' β' G' cq'' hβ' hg' =>
        hL (qq'.trans (qc.trans cq'')) hβ' hg'
      have hres := hj bc hγ hL' le_rfl hβ (univDQ.weaken hg qc le_rfl)
      refine ⟨_, hres, ?_⟩
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, k, hk, rfl⟩, rfl⟩
      obtain ⟨j, hj', hle⟩ := hs (bc.trans hx) hk
      exact ⟨_, ⟨v, hv, _, ⟨u, hu, j, hj', rfl⟩, rfl⟩, hle u v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univDQ.join ⟨q', le_rfl, _, sub h ((bp.trans pq).trans qq') le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q', qa, _, hz.trans_le (nextVebWith_mono_left
        (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))) β),
        sub h ((bp.trans pq).trans qq') le_rfl⟩
    obtain ⟨y, hy, hcy, hm⟩ := interpNextVebWithQ α e c ht hβ hz
    obtain ⟨b, ba, w, hj, hs⟩ := co a e ((pq.trans qq').trans_lt qa) y hy hcy
    exact ⟨_, max_lt ba qa, nextVebWith α (bill γ w) β,
      hm.trans_le (nextVebWith_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (add_one_le_of_lt hj))) β),
      sub hs (le_max_left ..) (le_max_right ..)⟩

theorem nextVebSchemeQ (α : O) : SchemeQ (nextVebTestQ α) bark where
  trans := fun h₁ h₂ u v => chain (h₁ u v) (h₂ u v)
  lim := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  zero := by
    intro p t K d q γ L pq hγ hL
    have aux (j : ℕ) : ∃ H, nextVebWoodQ α (γ + ω ^ t * (j : O)) q H ∧
        ∀ u, L u → ∀ k, K k → H (k^[j] u) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨L, hL, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        have hpos : 0 < γ + ω ^ t * (j : O) := hγ.trans_le le_self_add
        refine ⟨_, d pq hpos hr, fun u hu k hk => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh u hu k hk, k, hk, rfl⟩
    intro q' β G qq' hβ hg
    have sub (n : ℕ) : Part univDQ.r univDQ.R
        (pair (fun v u => u v) G (pair (fun u c => c u) L (pair bark K (· = .z))))
        q' (nextVebWith α (γ + ω ^ t * ((2 ^ n : ℕ) : O)) β) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨_, hr qq' hβ hg, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨k, hk, _, rfl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨v, hv, _, hh u hu k hk, rfl⟩, ?_⟩
      rw [bark]; exact .lim (n := n) (.same _)
    rw [bill, opow_add_one]
    refine univDQ.join ⟨q', le_rfl, _, sub 0⟩ ?_
    intro a e qa z hz c
    have hlim : IsSuccLimit (γ + ω ^ t * ω) := by
      rw [← opow_add_one]; exact isSuccLimit_add_omega0_opow γ (zero_lt_one.trans_le le_add_self)
    have hz' := hz.trans_le (nextVebWith_le_iSup_of_limit hlim.pos (fun _ h => hlim.add_one_lt h) β)
    obtain ⟨⟨δ, hδ⟩, hltδ⟩ := Ordinal.lt_iSup_iff.mp hz'
    obtain ⟨n, hn⟩ := dyCof ((isNormal_add_right γ).comp (isNormal_mul_right (opow_pos t omega0_pos))) hδ
    have hbound : veblenWith (T α) δ (β + 1) ≤ nextVebWith α (γ + ω ^ t * ((2 ^ n : ℕ) : O)) β := by
      calc veblenWith (T α) δ (β + 1)
          ≤ veblenWith (T α) δ (nextVebWith α (γ + ω ^ t * ((2 ^ n : ℕ) : O)) β) :=
            (veblenWith_T_normal α δ).monotone (add_one_le_nextVebWith α _ β)
        _ = nextVebWith α (γ + ω ^ t * ((2 ^ n : ℕ) : O)) β := veblenWith_nextVebWith hn
    exact ⟨q', qa, _, hltδ.trans_le hbound, sub n⟩

def queryBNextVebQ (α : O) : TestQ D :=
  promoteQ (nextVebTestQ α) queryB Branch (fun _ _ => .same _) (fun h c => queryB_branch_mono h c)

theorem queryBNextVebQ_isBaseQ (α : O) : IsBaseQ (queryBNextVebQ α) where
  rel := rfl
  zero := by
    change LiftQ (nextVebTestQ α) queryB _ _ _
    intro p v G _ r
    apply diagonalQ (nextVebSchemeQ α) r
    rintro x _ _ ⟨k, hk, _, rfl, rfl⟩
    refine ⟨k, hk, fun u w => ?_⟩
    rw [queryB]; exact .ask (.same _)
  succ := fun d => riseQ (nextVebTestQ α) queryB D.s (fun _ _ _ n _ _ => by
    rw [queryB]; exact .lim (n := n) (.same _)) d

/-- `C_iter 1` satisfies `(nextVebTestQ α).R 0 0 (one (C_iter 1))` for every ordinal `α`. -/
theorem C1_nextVebTestQ (α : O) : (nextVebTestQ α).R 0 0 (one (C_iter 1)) := by
  intro q γ L _ hγ hL q' β G qq' hβ hg
  rw [bill, opow_zero]
  have h1 : univDQ.R q' (nextVebWith α γ β) (pair (fun v u => u v) G L) :=
    hL qq' hβ hg
  obtain ⟨z₀, hz₀⟩ := exists_veblenWith_T_eq_of_fix hγ (fun ξ hξ => veblenWith_nextVebWith (α := α) (β := β) hξ)
  have hz₀_ge : Ω ≤ veblenWith (T α) γ z₀ := hz₀.symm ▸ hβ.trans (lt_nextVebWith α γ β).le
  let Φ : O → O := fun x => veblenWith (T α) γ (z₀ + x)
  have hΦ : InterpΦQ Φ := interpΦQ_veblenWith_T_shift α γ z₀ hz₀_ge
  have hΦE : ∀ x, E (Φ x) := fun x => veblenWith_T_E α γ (z₀ + x)
  have hL_wood : (woodTestQ Φ hΦ).R q' 0 L := by
    intro q'' x G'' q'q'' hx
    rw [bill, opow_zero]
    have hgeΩ : Ω ≤ Φ x := hz₀_ge.trans ((veblenWith_T_normal α γ).monotone le_self_add)
    have hres := hL (qq'.trans q'q'') hgeΩ hx
    have heq : nextVebWith α γ (Φ x) = Φ (x + 1) := by
      change nextVebWith α γ (veblenWith (T α) γ (z₀ + x)) = veblenWith (T α) γ (z₀ + (x + 1))
      rw [nextVebWith_veblenWith hγ, add_assoc]
    rwa [heq] at hres
  let seq : ℕ → O := Nat.rec 0 (fun _ x => x + Φ x)
  have hiter_le (k : ℕ) : (veblenWith (T α) γ)^[k] (β + 1) ≤ Φ (seq k) := by
    induction k with
    | zero =>
      change β + 1 ≤ veblenWith (T α) γ (z₀ + 0)
      rw [add_zero, hz₀]; exact add_one_le_nextVebWith α γ β
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change veblenWith (T α) γ ((veblenWith (T α) γ)^[k] (β + 1)) ≤
        veblenWith (T α) γ (z₀ + (seq k + Φ (seq k)))
      exact (veblenWith_T_normal α γ).monotone (ih.trans (le_add_self.trans le_add_self))
  have h1' : univDQ.R q' (Φ (seq 0)) (pair (fun v u => mu u v) G L) := by
    apply univDQ.project (by
      change univDQ.R q' (veblenWith (T α) γ (z₀ + 0)) _
      rw [add_zero, hz₀]; exact h1)
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
  have aux (k : ℕ) : ∃ H, univDQ.R q' (Φ (seq k)) H ∧
      ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v) := by
    induction k with
    | zero =>
      exact ⟨pair (fun v u => mu u v) G L, h1', fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestQ hΦ hΦE le_rfl hL_wood hr
      refine ⟨_, hr', fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 1)))) q' (Φ (seq (2 ^ (n + 1) - 1))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ (n + 1) - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega
    refine ⟨(mu u)^[2 ^ (n + 1) - 1 + 1] v, hh v hv u hu, ?_⟩
    rw [hpow]
    have hb1 : Branch x ((mu u)^[2 ^ (n + 1)] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := n + 1) (.same _)
    have hb2 : Branch x (wood (mu u) .z v) (mu (mu u) v) := mu_ge_wood_zero x (mu u) v
    have hb3 : Branch x (mu (mu u) v) (C_iter 1 u v) := C_double_le_succ 0 x u v
    exact chain hb1 (chain hb2 hb3)
  rw [nextVebWith_add_one_eq_nfp]
  refine univDQ.join ⟨q', le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le; omega
  have hseq_mono : ∀ {j m : ℕ}, j ≤ m → Φ (seq j) ≤ Φ (seq m) := by
    intro j m h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hΦ.normal.monotone le_self_add)
  exact ⟨q', qa, _, hk.trans_le ((hiter_le k).trans (hseq_mono hle)), sub k⟩

/-- Uniform `nextT`-advancing property on `U = D → D`. -/
def nextTWoodQ (α p : O) (L : Fam U) : Prop :=
  ∀ ⦃q β G⦄, p ≤ q → Ω ≤ β → univDQ.R q β G →
    univDQ.R q (nextT α β) (pair (fun v u => u v) G L)

/-- Any `L` satisfying `nextTWoodQ α` yields `C_iter 1 L` satisfying `nextVebWoodQ α 1`. -/
theorem C1_nextVebWoodQ_one_of_nextTWoodQ {α p : O} {L : Fam U} (hL : nextTWoodQ α p L) :
    nextVebWoodQ α 1 p (pair (fun u c => c u) L (one (C_iter 1))) := by
  intro q β G pq hβ hg
  have h1 : univDQ.R q (nextT α β) (pair (fun v u => u v) G L) := hL pq hβ hg
  obtain ⟨z₀, hz₀⟩ := nextT_in_range α β
  have hz₀_ge : Ω ≤ T α z₀ := hz₀.symm ▸ hβ.trans (lt_nextT α β).le
  let Φ : O → O := fun x => T α (z₀ + x)
  have hΦ : InterpΦQ Φ := interpΦQ_T_shift α z₀ hz₀_ge
  have hΦE : ∀ x, E (Φ x) := fun x => T_E α (z₀ + x)
  have hL_wood : (woodTestQ Φ hΦ).R q 0 L := by
    intro q' x G' qq' hx
    rw [bill, opow_zero]
    have hgeΩ : Ω ≤ Φ x := hz₀_ge.trans ((T_normal α).monotone le_self_add)
    have hres := hL (pq.trans qq') hgeΩ hx
    have heq : nextT α (Φ x) = Φ (x + 1) := by
      change nextT α (T α (z₀ + x)) = T α (z₀ + (x + 1))
      refine le_antisymm ?_ ?_
      · apply nextT_le_of_mem_range
        exact (T_normal α).strictMono (by rw [← add_assoc]; exact lt_add_one _)
      · have hlt : T α (z₀ + x) < T α (sInf {w : O | T α (z₀ + x) < T α w}) := lt_nextT α _
        have hlt' : z₀ + x < sInf {w : O | T α (z₀ + x) < T α w} :=
          (T_normal α).strictMono.lt_iff_lt.mp hlt
        rw [← add_assoc]
        exact (T_normal α).monotone (add_one_le_of_lt hlt')
    rwa [heq] at hres
  let seq : ℕ → O := Nat.rec 0 (fun _ x => x + Φ x)
  have hiter_le (k : ℕ) : (T α)^[k] (β + 1) ≤ Φ (seq k) := by
    induction k with
    | zero =>
      change β + 1 ≤ T α (z₀ + 0)
      rw [add_zero, hz₀]; exact add_one_le_nextT α β
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change T α ((T α)^[k] (β + 1)) ≤ T α (z₀ + (seq k + Φ (seq k)))
      exact (T_normal α).monotone (ih.trans (le_add_self.trans le_add_self))
  have h1' : univDQ.R q (Φ (seq 0)) (pair (fun v u => mu u v) G L) := by
    apply univDQ.project (by
      change univDQ.R q (T α (z₀ + 0)) _
      rw [add_zero, hz₀]; exact h1)
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
  have aux (k : ℕ) : ∃ H, univDQ.R q (Φ (seq k)) H ∧
      ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v) := by
    induction k with
    | zero => exact ⟨pair (fun v u => mu u v) G L, h1', fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestQ hΦ hΦE le_rfl hL_wood hr
      refine ⟨_, hr', fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 1)))) q (Φ (seq (2 ^ (n + 1) - 1))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ (n + 1) - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; omega
    refine ⟨(mu u)^[2 ^ (n + 1) - 1 + 1] v, hh v hv u hu, ?_⟩
    rw [hpow]
    have hb1 : Branch x ((mu u)^[2 ^ (n + 1)] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := n + 1) (.same _)
    have hb2 : Branch x (wood (mu u) .z v) (mu (mu u) v) := mu_ge_wood_zero x (mu u) v
    have hb3 : Branch x (mu (mu u) v) (C_iter 1 u v) := C_double_le_succ 0 x u v
    exact chain hb1 (chain hb2 hb3)
  have h1_eq : nextVebWith α 1 β = ⨆ n : ℕ, (T α)^[n] (β + 1) := by
    rw [show (1 : O) = 0 + 1 by simp, nextVebWith_add_one_eq_nfp]
    simp only [veblenWith_zero, zero_add]
  rw [h1_eq]
  refine univDQ.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le; omega
  have hseq_mono : ∀ {j m : ℕ}, j ≤ m → Φ (seq j) ≤ Φ (seq m) := by
    intro j m h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (hΦ.normal.monotone le_self_add)
  exact ⟨q, qa, _, hk.trans_le ((hiter_le k).trans (hseq_mono hle)), sub k⟩

/-- Diagonalizing `nextVebTestQ α`: `C_iter 3 L` advances any `t ≥ Ω` to `nextVebWith α t t`. -/
theorem C3_nextVebWith_diag {α p : O} {L : Fam U} (hL : nextTWoodQ α p L)
    {q t : O} {G : Fam D} (pq : p ≤ q) (ht : Ω ≤ t) (hg : univDQ.R q t G) :
    univDQ.R q (nextVebWith α t t)
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 3)))) := by
  have hqb : LiftQ (nextVebTestQ α) queryB q t G :=
    univDQ_to_base hg (queryBNextVebQ α) (queryBNextVebQ_isBaseQ α)
  have h1 : (nextVebTestQ α).R q (bill 0 t) (pair queryB (one (C_iter 1)) G) :=
    hqb le_rfl ((nextVebTestQ α).weaken (C1_nextVebTestQ α) (zero_le (a := q)) le_rfl)
  have hL2 : nextVebWoodQ α 1 q (pair (fun u c => c u) L (one (C_iter 2))) := by
    intro q' β G' qq' hβ hg'
    apply univDQ.project (C1_nextVebWoodQ_one_of_nextTWoodQ hL (pq.trans qq') hβ hg')
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    exact ⟨C_iter 1 u v, ⟨v, hv, _, ⟨u, hu, C_iter 1, rfl, rfl⟩, rfl⟩,
      C_iter_le_of_le (by omega : 1 ≤ 2) x u v⟩
  have hres := h1 le_rfl zero_lt_one hL2 le_rfl ht hg
  have hle_idx : t ≤ bill 1 (bill 0 t) := by
    calc t ≤ ω ^ t := right_le_opow t one_lt_omega0
      _ = bill 0 t := by rw [bill, zero_add]
      _ ≤ ω ^ (bill 0 t) := right_le_opow _ one_lt_omega0
      _ ≤ bill 1 (bill 0 t) := le_add_self
  apply univDQ.project (univDQ.weaken hres le_rfl (nextVebWith_mono_left hle_idx t))
  rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
  refine ⟨queryB (C_iter 1) v (C_iter 2 u) v,
    ⟨v, hv, _, ⟨C_iter 2 u, ⟨u, hu, C_iter 2, rfl, rfl⟩, queryB (C_iter 1) v,
      ⟨C_iter 1, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  change Branch x (C_iter 2 (C_iter 2 u) v) (C_iter 3 u v)
  exact C_double_le_succ 2 x u v

/-- Uniform single-operator layer-boost: `C_iter 4` advances `nextTWoodQ α` to `nextTWoodQ (α + 1)`
for EVERY ordinal `α : O` and EVERY `L : Fam U`. -/
theorem C4_layer_boost {α p : O} {L : Fam U} (hL : nextTWoodQ α p L) :
    nextTWoodQ (α + 1) p (pair (fun u c => c u) L (one (C_iter 4))) := by
  intro q β G pq hβ hg
  let g : O → O := fun x => nextVebWith α x x
  have hge_Omega (k : ℕ) : Ω ≤ g^[k] β := by
    induction k with
    | zero => exact hβ
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_nextVebWith α _ _).le
  have hmono : ∀ {j m : ℕ}, j ≤ m → g^[j] β ≤ g^[m] β := by
    intro j m h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_nextVebWith α _ _).le
  have aux (k : ℕ) : ∃ H, univDQ.R q (g^[k] β) H ∧
      ∀ v, G v → ∀ u, L u → H ((C_iter 3 u)^[k] v) := by
    induction k with
    | zero => exact ⟨G, hg, fun v hv _ _ => hv⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := C3_nextVebWith_diag hL pq (hge_Omega k) hr
      rw [Function.iterate_succ_apply']
      refine ⟨_, hr', fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(C_iter 3 u)^[k] v, hh v hv u hu, C_iter 3 u, ⟨u, hu, C_iter 3, rfl, rfl⟩, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 4)))) q (g^[2 ^ n] β) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    refine ⟨(C_iter 3 u)^[2 ^ n] v, hh v hv u hu, ?_⟩
    have hb1 : Branch x ((C_iter 3 u)^[2 ^ n] v) (wood (C_iter 3 u) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have hb2 : Branch x (wood (C_iter 3 u) .z v) (mu (C_iter 3 u) v) :=
      mu_ge_wood_zero x (C_iter 3 u) v
    have hb3 : Branch x (mu (C_iter 3 u) v) (C_iter 3 (C_iter 3 u) v) :=
      C_iter_le_of_le (Nat.zero_le 3) x (C_iter 3 u) v
    have hb4 : Branch x (C_iter 3 (C_iter 3 u) v) (C_iter 4 u v) :=
      C_double_le_succ 3 x u v
    exact chain hb1 (chain hb2 (chain hb3 hb4))
  let X : O := ⨆ n : ℕ, g^[n] β
  have hjoin : univDQ.R q X
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 4)))) := by
    refine univDQ.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    exact ⟨q, qa, _, hk.trans_le (hmono Nat.lt_two_pow_self.le), sub k⟩
  have hβX : β < X :=
    (lt_nextVebWith α β β).trans_le (Ordinal.le_iSup (fun n : ℕ => g^[n] β) 1)
  have hXlim : IsSuccLimit X := by
    refine isSuccLimit_of_pos_add_one ((zero_le (a := β)).trans_lt hβX) fun z hz => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    calc z + 1 ≤ g^[k] β := add_one_le_of_lt hk
      _ < g (g^[k] β) := lt_nextVebWith α _ _
      _ = g^[k + 1] β := (Function.iterate_succ_apply' g k β).symm
      _ ≤ X := Ordinal.le_iSup (fun n : ℕ => g^[n] β) (k + 1)
  have hfix : veblenWith (T α) X 0 = X := by
    refine le_antisymm ?_ ((veblenWith_T_diag_normal α).strictMono.id_le X)
    rw [(veblenWith_T_diag_normal α).apply_of_isSuccLimit hXlim]
    refine Ordinal.iSup_le fun y => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp y.2
    calc veblenWith (T α) y.1 0
        ≤ veblenWith (T α) y.1 (g^[k + 1] β) :=
          (veblenWith_T_normal α y.1).monotone (zero_le (a := _))
      _ = g^[k + 1] β := by
          rw [Function.iterate_succ_apply']
          exact veblenWith_nextVebWith hk
      _ ≤ X := Ordinal.le_iSup (fun n : ℕ => g^[n] β) (k + 1)
  exact univDQ.weaken hjoin le_rfl (nextT_succ_le_of_fix hβX hfix)

/-! ## Section 5: Transfinite `bark` Across `TΩ` Layers and Quaternary Veblen `Q` -/

/-- Layer-level `bark` test: `nextTTestQ.R p t K` means `K` advances `nextTWoodQ α` to
`nextTWoodQ (bill α t)` for EVERY ordinal `α : O`. -/
def nextTTestQ : TestQ C where
  r := barkRel
  refl := fun _ _ _ _ => .same _
  R := fun p t K =>
    ∀ ⦃q α L⦄, p ≤ q → nextTWoodQ α q L →
      nextTWoodQ (bill α t) q (pair (fun u c => c u) L K)
  join := by
    intro p t K first co q α L pq hL q' β G qq' hβ hg
    have sub {b w} (h : Part barkRel (fun p t K => ∀ ⦃q α L⦄, p ≤ q → nextTWoodQ α q L →
        nextTWoodQ (bill α t) q (pair (fun u c => c u) L K)) K b w) {c} (bc : b ≤ c) (qc : q' ≤ c) :
        Part univDQ.r univDQ.R
          (pair (fun v u => u v) G (pair (fun u c => c u) L K)) c (nextT (bill α w) β) := by
      obtain ⟨J, hj, hs⟩ := h
      have hL' : nextTWoodQ α c L := fun q'' β' G' cq'' hβ' hg' =>
        hL (qq'.trans (qc.trans cq'')) hβ' hg'
      have hres := hj bc hL' le_rfl hβ (univDQ.weaken hg qc le_rfl)
      refine ⟨_, hres, ?_⟩
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, k, hk, rfl⟩, rfl⟩
      obtain ⟨j, hj', hle⟩ := hs (bc.trans hx) hk
      exact ⟨_, ⟨v, hv, _, ⟨u, hu, j, hj', rfl⟩, rfl⟩, hle u v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univDQ.join ⟨q', le_rfl, _, sub h ((bp.trans pq).trans qq') le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | ht
    · exact ⟨q', qa, _, hz.trans_le (nextT_mono_left
        (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))) β),
        sub h ((bp.trans pq).trans qq') le_rfl⟩
    obtain ⟨y, hy, hcy, hm⟩ := interpNextTQ e c ht hβ hz
    obtain ⟨b, ba, w, hj, hs⟩ := co a e ((pq.trans qq').trans_lt qa) y hy hcy
    exact ⟨_, max_lt ba qa, nextT (bill α w) β,
      hm.trans_le (nextT_mono_left (add_le_add le_rfl (opow_le_opow_right omega0_pos
        (add_one_le_of_lt hj))) β),
      sub hs (le_max_left ..) (le_max_right ..)⟩

theorem nextTSchemeQ : SchemeQ nextTTestQ bark where
  trans := fun h₁ h₂ u v => chain (h₁ u v) (h₂ u v)
  lim := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  zero := by
    intro p t K d q α L pq hL
    have aux (j : ℕ) : ∃ H, nextTWoodQ (α + ω ^ t * (j : O)) q H ∧
        ∀ u, L u → ∀ k, K k → H (k^[j] u) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨L, hL, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d pq hr, fun u hu k hk => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh u hu k hk, k, hk, rfl⟩
    intro q' β G qq' hβ hg
    have sub (n : ℕ) : Part univDQ.r univDQ.R
        (pair (fun v u => u v) G (pair (fun u c => c u) L (pair bark K (· = .z))))
        q' (nextT (α + ω ^ t * ((2 ^ n : ℕ) : O)) β) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨_, hr qq' hβ hg, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨k, hk, _, rfl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨v, hv, _, hh u hu k hk, rfl⟩, ?_⟩
      rw [bark]; exact .lim (n := n) (.same _)
    rw [bill, opow_add_one]
    refine univDQ.join ⟨q', le_rfl, _, sub 0⟩ ?_
    intro a e qa z hz c
    have hlim : IsSuccLimit (α + ω ^ t * ω) := by
      rw [← opow_add_one]; exact isSuccLimit_add_omega0_opow α (zero_lt_one.trans_le le_add_self)
    have hz' := hz.trans_le (nextT_limit_le_iSup hlim β)
    obtain ⟨⟨δ, hδ⟩, hltδ⟩ := Ordinal.lt_iSup_iff.mp hz'
    obtain ⟨n, hn⟩ := dyCof ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos))) hδ
    have hbound : nextT δ β ≤ nextT (α + ω ^ t * ((2 ^ n : ℕ) : O)) β :=
      nextT_mono_left hn.le β
    exact ⟨q', qa, _, hltδ.trans_le hbound, sub n⟩

def queryBNextTQ : TestQ D :=
  promoteQ nextTTestQ queryB Branch (fun _ _ => .same _) (fun h c => queryB_branch_mono h c)

theorem queryBNextTQ_isBaseQ : IsBaseQ queryBNextTQ where
  rel := rfl
  zero := by
    change LiftQ nextTTestQ queryB _ _ _
    intro p v G _ r
    apply diagonalQ nextTSchemeQ r
    rintro x _ _ ⟨k, hk, _, rfl, rfl⟩
    refine ⟨k, hk, fun u w => ?_⟩
    rw [queryB]; exact .ask (.same _)
  succ := fun d => riseQ nextTTestQ queryB D.s (fun _ _ _ n _ _ => by
    rw [queryB]; exact .lim (n := n) (.same _)) d

/-- Base layer `α = 0`: `C_iter 1 seed` satisfies `nextTWoodQ 0 0 (one (C_iter 1 seed))`. -/
theorem C1_seed_nextTWoodQ_zero : nextTWoodQ 0 0 (one (C_iter 1 seed)) := by
  intro q β G _ hβ hg
  let f : O → O := fun x => x + ω ^ ω ^ x
  have hiter_le (k : ℕ) : (fun x : O => ω ^ x)^[k] (β + 1) ≤ f^[k + 1] β := by
    induction k with
    | zero =>
      change β + 1 ≤ β + ω ^ ω ^ β
      exact add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos _ omega0_pos))
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc ω ^ ((fun x : O => ω ^ x)^[k] (β + 1))
          ≤ ω ^ (f^[k + 1] β) := (isNormal_opow one_lt_omega0).monotone ih
        _ ≤ ω ^ ω ^ (f^[k + 1] β) :=
            (isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0)
        _ ≤ f^[k + 1] β + ω ^ ω ^ (f^[k + 1] β) := le_add_self
  have hmono : ∀ {j m : ℕ}, j ≤ m → f^[j] β ≤ f^[m] β := by
    intro j m h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans le_self_add
  have aux (k : ℕ) : ∃ H, univDQ.R q (f^[k] β) H ∧ ∀ v, G v → H ((mu seed)^[k] v) := by
    induction k with
    | zero => exact ⟨G, hg, fun v hv => hv⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_seed_stepQ hr
      rw [Function.iterate_succ_apply']
      refine ⟨_, hr', fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu seed)^[k] v, hh v hv, seed, rfl, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R
      (pair (fun v u => u v) G (one (C_iter 1 seed))) q (f^[2 ^ n] β) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    refine ⟨(mu seed)^[2 ^ n] v, hh v hv, ?_⟩
    have hb1 : Branch x ((mu seed)^[2 ^ n] v) (wood (mu seed) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have hb2 : Branch x (wood (mu seed) .z v) (mu (mu seed) v) :=
      mu_ge_wood_zero x (mu seed) v
    have hb3 : Branch x (mu (mu seed) v) (C_iter 1 seed v) :=
      C_double_le_succ 0 x seed v
    exact chain hb1 (chain hb2 hb3)
  have hjoin : univDQ.R q (⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (β + 1))
      (pair (fun v u => u v) G (one (C_iter 1 seed))) := by
    refine univDQ.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    have hle : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    exact ⟨q, qa, _, hk.trans_le ((hiter_le k).trans (hmono hle)), sub (k + 1)⟩
  exact univDQ.weaken hjoin le_rfl (nextT_zero_le_nfp β)

/-- `C_iter 4` satisfies `nextTTestQ.R 0 0 (one (C_iter 4))`. -/
theorem C4_nextTTestQ : nextTTestQ.R 0 0 (one (C_iter 4)) := by
  intro q α L _ hL
  rw [bill, opow_zero]
  exact C4_layer_boost hL

/-- Diagonalizing `nextTTestQ`: `C_iter 6 seed` advances any `t ≥ Ω` to `nextT t t`. -/
theorem C6_seed_nextT_diag {q t : O} {G : Fam D} (ht : Ω ≤ t) (hg : univDQ.R q t G) :
    univDQ.R q (nextT t t) (pair (fun v u => u v) G (one (C_iter 6 seed))) := by
  have hqb : LiftQ nextTTestQ queryB q t G :=
    univDQ_to_base hg queryBNextTQ queryBNextTQ_isBaseQ
  have h4 : nextTTestQ.R q (bill 0 t) (pair queryB (one (C_iter 4)) G) :=
    hqb le_rfl (nextTTestQ.weaken C4_nextTTestQ (zero_le (a := q)) le_rfl)
  have hL5 : nextTWoodQ 0 q (one (C_iter 5 seed)) := by
    intro q' β G' _ hβ hg'
    apply univDQ.project (C1_seed_nextTWoodQ_zero (zero_le (a := q')) hβ hg')
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    exact ⟨C_iter 1 seed v, ⟨v, hv, C_iter 1 seed, rfl, rfl⟩,
      C_iter_le_of_le (by omega : 1 ≤ 5) x seed v⟩
  have hres := h4 le_rfl hL5 le_rfl ht hg
  have hle_idx : t ≤ bill 0 (bill 0 t) := by
    calc t ≤ ω ^ t := right_le_opow t one_lt_omega0
      _ = bill 0 t := by rw [bill, zero_add]
      _ ≤ ω ^ (bill 0 t) := right_le_opow _ one_lt_omega0
      _ = bill 0 (bill 0 t) := by simp [bill]
  apply univDQ.project (univDQ.weaken hres le_rfl (nextT_mono_left hle_idx t))
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨queryB (C_iter 4) v (C_iter 5 seed) v,
    ⟨v, hv, _, ⟨C_iter 5 seed, rfl, queryB (C_iter 4) v, ⟨C_iter 4, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  change Branch x (C_iter 5 (C_iter 5 seed) v) (C_iter 6 seed v)
  exact C_double_le_succ 5 x seed v

/-- Quaternary Veblen `Q` step: `C_iter 7 seed` satisfies `(woodTestQ Q interpΦQ_Q).R 0 0 (one (C_iter 7 seed))`. -/
theorem C7_seed_woodTestQ_Q : (woodTestQ Q interpΦQ_Q).R 0 0 (one (C_iter 7 seed)) := by
  intro q β G _ hg
  rw [bill, opow_zero]
  let h : O → O := fun x => nextT x x
  have hge_Omega (k : ℕ) : Ω ≤ h^[k] (Q β) := by
    induction k with
    | zero => exact Q_ge_Omega β
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_nextT _ _).le
  have hmono : ∀ {j m : ℕ}, j ≤ m → h^[j] (Q β) ≤ h^[m] (Q β) := by
    intro j m hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt_nextT _ _).le
  have aux (k : ℕ) : ∃ H, univDQ.R q (h^[k] (Q β)) H ∧
      ∀ v, G v → H ((C_iter 6 seed)^[k] v) := by
    induction k with
    | zero => exact ⟨G, hg, fun v hv => hv⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := C6_seed_nextT_diag (hge_Omega k) hr
      rw [Function.iterate_succ_apply']
      refine ⟨_, hr', fun v hv => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(C_iter 6 seed)^[k] v, hh v hv, C_iter 6 seed, rfl, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R
      (pair (fun v u => u v) G (one (C_iter 7 seed))) q (h^[2 ^ n] (Q β)) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    refine ⟨(C_iter 6 seed)^[2 ^ n] v, hh v hv, ?_⟩
    have hb1 : Branch x ((C_iter 6 seed)^[2 ^ n] v) (wood (C_iter 6 seed) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have hb2 : Branch x (wood (C_iter 6 seed) .z v) (mu (C_iter 6 seed) v) :=
      mu_ge_wood_zero x (C_iter 6 seed) v
    have hb3 : Branch x (mu (C_iter 6 seed) v) (C_iter 6 (C_iter 6 seed) v) :=
      C_iter_le_of_le (Nat.zero_le 6) x (C_iter 6 seed) v
    have hb4 : Branch x (C_iter 6 (C_iter 6 seed) v) (C_iter 7 seed v) :=
      C_double_le_succ 6 x seed v
    exact chain hb1 (chain hb2 (chain hb3 hb4))
  let Y : O := ⨆ n : ℕ, h^[n] (Q β)
  have hjoin : univDQ.R q Y (pair (fun v u => u v) G (one (C_iter 7 seed))) := by
    refine univDQ.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    exact ⟨q, qa, _, hk.trans_le (hmono Nat.lt_two_pow_self.le), sub k⟩
  have hQltY : Q β < Y :=
    (lt_nextT (Q β) (Q β)).trans_le (Ordinal.le_iSup (fun n : ℕ => h^[n] (Q β)) 1)
  have hYlim : IsSuccLimit Y := by
    refine isSuccLimit_of_pos_add_one ((zero_le (a := Q β)).trans_lt hQltY) fun z hz => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    calc z + 1 ≤ h^[k] (Q β) := add_one_le_of_lt hk
      _ < h (h^[k] (Q β)) := lt_nextT _ _
      _ = h^[k + 1] (Q β) := (Function.iterate_succ_apply' h k (Q β)).symm
      _ ≤ Y := Ordinal.le_iSup (fun n : ℕ => h^[n] (Q β)) (k + 1)
  have hfix : T Y 0 = Y := by
    refine le_antisymm ?_ (T_diag_normal.strictMono.id_le Y)
    rw [T_diag_normal.apply_of_isSuccLimit hYlim]
    refine Ordinal.iSup_le fun y => ?_
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp y.2
    calc T y.1 0 ≤ T y.1 (h^[k + 1] (Q β)) := (T_normal y.1).monotone (zero_le (a := _))
      _ = h^[k + 1] (Q β) := by
          rw [Function.iterate_succ_apply']
          exact T_fix_of_lt hk _
      _ ≤ Y := Ordinal.le_iSup (fun n : ℕ => h^[n] (Q β)) (k + 1)
  have hmem : Y ∈ Set.range (deriv (fun α => T α 0)) :=
    mem_range_deriv_of_fp T_diag_normal hfix
  obtain ⟨z, hz⟩ := hmem
  have hlt_idx : Ω + β < z := by
    have : deriv (fun α => T α 0) (Ω + β) < deriv (fun α => T α 0) z := by
      rw [hz]; exact hQltY
    exact (isNormal_deriv (fun α => T α 0)).strictMono.lt_iff_lt.mp this
  have hle_Q : Q (β + 1) ≤ Y := by
    rw [← hz, Q, ← add_assoc]
    exact (isNormal_deriv (fun α => T α 0)).monotone (add_one_le_of_lt hlt_idx)
  exact univDQ.weaken hjoin le_rfl hle_Q

private theorem add_lt_Omega {a b : O} (ha : a < Ω) (hb : b < Ω) : a + b < Ω := by
  have ha' : a.card < Cardinal.aleph 1 := Cardinal.lt_omega_iff_card_lt.mp ha
  have hb' : b.card < Cardinal.aleph 1 := Cardinal.lt_omega_iff_card_lt.mp hb
  refine Cardinal.lt_omega_iff_card_lt.mpr ?_
  rw [Ordinal.card_add]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) ha' hb'

private theorem opow_omega0_lt_Omega {a : O} (ha : a < Ω) : ω ^ a < Ω := by
  have hE : ω ^ Ω = Ω := bandZero ▸ bandE 0
  calc ω ^ a < ω ^ Ω := (isNormal_opow one_lt_omega0).strictMono ha
    _ = Ω := hE

private theorem isSuccLimit_of_E {x : O} (hx : E x) : IsSuccLimit x := by
  have hpos : 0 < x := by
    rw [← hx]; exact opow_pos x omega0_pos
  refine isSuccLimit_of_pos_add_one hpos fun γ hγ => ?_
  have h1 : (1 : O) < x := by
    calc (1 : O) = ω ^ (0 : O) := (opow_zero ω).symm
      _ < ω ^ x := (isNormal_opow one_lt_omega0).strictMono hpos
      _ = x := hx
  exact isPrincipal_add_of_E hx hγ h1

private theorem add_eq_of_lt_of_E {a x : O} (hx : E x) (h : a < x) : a + x = x := by
  refine le_antisymm ?_ le_add_self
  rw [(isNormal_add_right a).apply_of_isSuccLimit (isSuccLimit_of_E hx)]
  exact Ordinal.iSup_le fun y => (isPrincipal_add_of_E hx h y.2).le

private theorem isSuccLimit_Omega : IsSuccLimit Ω :=
  isSuccLimit_of_E (bandZero ▸ bandE 0)

/-- Regularity helper: any countable supremum of ordinals `< Ω` is `< Ω`. -/
theorem iSup_lt_Omega_of_countable {ι : Type*} [Countable ι] {f : ι → O}
    (hf : ∀ i, f i < Ω) : (⨆ i, f i) < Ω :=
  Ordinal.iSup_lt_omega_one hf

/-- For any normal function `f` preserving `< Ω`, `deriv f` also preserves `< Ω` and fixes `Ω`. -/
theorem deriv_lt_Omega_of_lt_Omega {f : O → O} (hf : IsNormal f)
    (hΩ : ∀ x < Ω, f x < Ω) : ∀ x < Ω, deriv f x < Ω := by
  intro x
  induction x using Ordinal.limitRecOn with
  | zero =>
    intro _
    have hiter (n : ℕ) : f^[n] 0 < Ω := by
      induction n with
      | zero => exact omega_pos 1
      | succ n ih => rw [Function.iterate_succ_apply']; exact hΩ _ ih
    have hfix : f (⨆ n : ℕ, f^[n] 0) = ⨆ n : ℕ, f^[n] 0 := by
      refine le_antisymm ?_ (hf.strictMono.id_le _)
      rw [hf.map_iSup Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      rw [← Function.iterate_succ_apply' f n 0]
      exact Ordinal.le_iSup (fun n : ℕ => f^[n] 0) (n + 1)
    obtain ⟨z, hz⟩ := mem_range_deriv_of_fp hf hfix
    have hle : deriv f 0 ≤ ⨆ n : ℕ, f^[n] 0 := by
      rw [← hz]; exact (isNormal_deriv f).monotone (zero_le (a := z))
    exact hle.trans_lt (iSup_lt_Omega_of_countable hiter)
  | add_one y ih =>
    intro hy1
    have hy : y < Ω := (lt_add_one y).trans hy1
    have hdy1 : deriv f y + 1 < Ω := add_lt_Omega (ih hy) (one_lt_omega0.trans omega0_lt_omega_one)
    have hiter (n : ℕ) : f^[n] (deriv f y + 1) < Ω := by
      induction n with
      | zero => exact hdy1
      | succ n ihn => rw [Function.iterate_succ_apply']; exact hΩ _ ihn
    have hfix : f (⨆ n : ℕ, f^[n] (deriv f y + 1)) = ⨆ n : ℕ, f^[n] (deriv f y + 1) := by
      refine le_antisymm ?_ (hf.strictMono.id_le _)
      rw [hf.map_iSup Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      rw [← Function.iterate_succ_apply' f n (deriv f y + 1)]
      exact Ordinal.le_iSup (fun n : ℕ => f^[n] (deriv f y + 1)) (n + 1)
    obtain ⟨z, hz⟩ := mem_range_deriv_of_fp hf hfix
    have hlt_y : deriv f y < deriv f z := by
      rw [hz]
      exact (lt_add_one _).trans_le (Ordinal.le_iSup (fun n : ℕ => f^[n] (deriv f y + 1)) 0)
    have hle : deriv f (y + 1) ≤ ⨆ n : ℕ, f^[n] (deriv f y + 1) := by
      rw [← hz]
      exact (isNormal_deriv f).monotone (add_one_le_of_lt ((isNormal_deriv f).strictMono.lt_iff_lt.mp hlt_y))
    exact hle.trans_lt (iSup_lt_Omega_of_countable hiter)
  | limit l hl ih =>
    intro hlΩ
    rw [(isNormal_deriv f).apply_of_isSuccLimit hl]
    haveI : Countable (Set.Iio l) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hlΩ)
    exact iSup_lt_Omega_of_countable fun y => ih y.1 y.2 (y.2.trans hlΩ)

theorem deriv_Omega_of_lt_Omega {f : O → O} (hf : IsNormal f)
    (hΩ : ∀ x < Ω, f x < Ω) : deriv f Ω = Ω := by
  refine le_antisymm ?_ ((isNormal_deriv f).strictMono.id_le Ω)
  rw [(isNormal_deriv f).apply_of_isSuccLimit isSuccLimit_Omega]
  exact Ordinal.iSup_le fun y => (deriv_lt_Omega_of_lt_Omega hf hΩ y.1 y.2).le

theorem veblenWith_T_lt_Omega (α : O) (hΩ : ∀ x < Ω, T α x < Ω) :
    ∀ γ < Ω, ∀ x < Ω, veblenWith (T α) γ x < Ω := by
  have hf : IsNormal (T α) := T_normal α
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro _ x hx
    rw [veblenWith_zero]; exact hΩ x hx
  | add_one δ ih =>
    intro hδ1 x hx
    rw [veblenWith_add_one hf]
    exact deriv_lt_Omega_of_lt_Omega (isNormal_veblenWith hf δ) (ih ((lt_add_one δ).trans hδ1)) x hx
  | limit l hl ih =>
    intro hlΩ x hx
    haveI : Countable (Set.Iio l) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hlΩ)
    have hstep : ∀ y < Ω, ∃ z < Ω, y < z ∧ z ∈ Set.range (veblenWith (T α) l) := by
      intro y hy
      let g : O → O := fun w => (⨆ ξ : Set.Iio l, veblenWith (T α) ξ.1 w) + 1
      have hg_lt (w : O) (hw : w < Ω) : g w < Ω :=
        add_lt_Omega (iSup_lt_Omega_of_countable fun ξ => ih ξ.1 ξ.2 (ξ.2.trans hlΩ) w hw)
          (one_lt_omega0.trans omega0_lt_omega_one)
      have hiter (n : ℕ) : g^[n] (y + 1) < Ω := by
        induction n with
        | zero => exact add_lt_Omega hy (one_lt_omega0.trans omega0_lt_omega_one)
        | succ n ihn => rw [Function.iterate_succ_apply']; exact hg_lt _ ihn
      let z := ⨆ n : ℕ, g^[n] (y + 1)
      have hzΩ : z < Ω := iSup_lt_Omega_of_countable hiter
      have hyz : y < z :=
        (lt_add_one y).trans_le (Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) 0)
      have hg_gt (w : O) : w < g w := by
        calc w ≤ veblenWith (T α) 0 w := (isNormal_veblenWith hf 0).strictMono.id_le w
          _ ≤ ⨆ ξ : Set.Iio l, veblenWith (T α) ξ.1 w :=
              Ordinal.le_iSup (fun ξ : Set.Iio l => veblenWith (T α) ξ.1 w) ⟨0, hl.pos⟩
          _ < g w := lt_add_one _
      have hzlim : IsSuccLimit z := by
        refine isSuccLimit_of_pos_add_one ((zero_le (a := y)).trans_lt hyz) fun u hu => ?_
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hu
        calc u + 1 ≤ g^[k] (y + 1) := add_one_le_of_lt hk
          _ < g (g^[k] (y + 1)) := hg_gt _
          _ = g^[k + 1] (y + 1) := (Function.iterate_succ_apply' g k (y + 1)).symm
          _ ≤ z := Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) (k + 1)
      have hmem : z ∈ Set.range (veblenWith (T α) l) := by
        refine exists_veblenWith_T_eq_of_fix hl.pos fun ξ hξ => ?_
        refine le_antisymm ?_ ((isNormal_veblenWith hf ξ).strictMono.id_le z)
        rw [(isNormal_veblenWith hf ξ).apply_of_isSuccLimit hzlim]
        refine Ordinal.iSup_le fun u => ?_
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp u.2
        calc veblenWith (T α) ξ u.1
            ≤ veblenWith (T α) ξ (g^[k] (y + 1)) := (isNormal_veblenWith hf ξ).monotone hk.le
          _ ≤ ⨆ ξ' : Set.Iio l, veblenWith (T α) ξ'.1 (g^[k] (y + 1)) :=
              Ordinal.le_iSup (fun ξ' : Set.Iio l => veblenWith (T α) ξ'.1 (g^[k] (y + 1))) ⟨ξ, hξ⟩
          _ ≤ g (g^[k] (y + 1)) := (lt_add_one _).le
          _ = g^[k + 1] (y + 1) := (Function.iterate_succ_apply' g k (y + 1)).symm
          _ ≤ z := Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) (k + 1)
      exact ⟨z, hzΩ, hyz, hmem⟩
    induction x using Ordinal.limitRecOn with
    | zero =>
      obtain ⟨z, hzΩ, _, ⟨w, hw⟩⟩ := hstep 0 (omega_pos 1)
      calc veblenWith (T α) l 0 ≤ veblenWith (T α) l w := (isNormal_veblenWith hf l).monotone (zero_le (a := w))
        _ = z := hw
        _ < Ω := hzΩ
    | add_one u ihu =>
      have hu : u < Ω := (lt_add_one u).trans hx
      obtain ⟨z, hzΩ, hlt, ⟨w, hw⟩⟩ := hstep (veblenWith (T α) l u) (ihu hu)
      have hlt_u : u < w := (isNormal_veblenWith hf l).strictMono.lt_iff_lt.mp (hw.symm ▸ hlt)
      calc veblenWith (T α) l (u + 1) ≤ veblenWith (T α) l w := (isNormal_veblenWith hf l).monotone (add_one_le_of_lt hlt_u)
        _ = z := hw
        _ < Ω := hzΩ
    | limit m hm ihm =>
      rw [(isNormal_veblenWith hf l).apply_of_isSuccLimit hm]
      haveI : Countable (Set.Iio m) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hx)
      exact iSup_lt_Omega_of_countable fun u => ihm u.1 u.2 (u.2.trans hx)

theorem T_lt_Omega : ∀ α < Ω, ∀ x < Ω, T α x < Ω := by
  intro α
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro _ x hx
    rw [T_zero]
    have heq : (Ordinal.epsilon : O → O) = deriv (fun z => ω ^ z) := by
      funext z
      rw [← veblen_one_eq_epsilon z, show (1 : O) = 0 + 1 by simp, veblen_add_one]
      congr 1; funext y; exact veblen_zero_apply y
    rw [heq]
    exact deriv_lt_Omega_of_lt_Omega (isNormal_opow one_lt_omega0)
      (fun y hy => opow_omega0_lt_Omega hy) x hx
  | add_one γ ih =>
    intro hγ1 x hx
    rw [T_succ]
    exact deriv_lt_Omega_of_lt_Omega (veblenWith_T_diag_normal γ)
      (fun ξ hξ => veblenWith_T_lt_Omega γ (ih ((lt_add_one γ).trans hγ1)) ξ hξ 0 (omega_pos 1)) x hx
  | limit l hl ih =>
    intro hlΩ x hx
    haveI : Countable (Set.Iio l) := by
      apply Cardinal.mk_le_aleph0_iff.mp
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hlΩ)
    have hstep : ∀ y < Ω, ∃ z < Ω, y < z ∧ z ∈ Set.range (T l) := by
      intro y hy
      let g : O → O := fun w => (⨆ ξ : Set.Iio l, T ξ.1 w) + 1
      have hg_lt (w : O) (hw : w < Ω) : g w < Ω :=
        add_lt_Omega (iSup_lt_Omega_of_countable fun ξ => ih ξ.1 ξ.2 (ξ.2.trans hlΩ) w hw)
          (one_lt_omega0.trans omega0_lt_omega_one)
      have hiter (n : ℕ) : g^[n] (y + 1) < Ω := by
        induction n with
        | zero => exact add_lt_Omega hy (one_lt_omega0.trans omega0_lt_omega_one)
        | succ n ihn => rw [Function.iterate_succ_apply']; exact hg_lt _ ihn
      let z := ⨆ n : ℕ, g^[n] (y + 1)
      have hzΩ : z < Ω := iSup_lt_Omega_of_countable hiter
      have hyz : y < z :=
        (lt_add_one y).trans_le (Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) 0)
      have hg_gt (w : O) : w < g w := by
        calc w ≤ T 0 w := (T_normal 0).strictMono.id_le w
          _ ≤ ⨆ ξ : Set.Iio l, T ξ.1 w :=
              Ordinal.le_iSup (fun ξ : Set.Iio l => T ξ.1 w) ⟨0, hl.pos⟩
          _ < g w := lt_add_one _
      have hzlim : IsSuccLimit z := by
        refine isSuccLimit_of_pos_add_one ((zero_le (a := y)).trans_lt hyz) fun u hu => ?_
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hu
        calc u + 1 ≤ g^[k] (y + 1) := add_one_le_of_lt hk
          _ < g (g^[k] (y + 1)) := hg_gt _
          _ = g^[k + 1] (y + 1) := (Function.iterate_succ_apply' g k (y + 1)).symm
          _ ≤ z := Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) (k + 1)
      have hmem : z ∈ Set.range (T l) := by
        rw [range_T_limit hl]
        intro ξ hξ
        refine le_antisymm ?_ ((T_normal ξ).strictMono.id_le z)
        rw [(T_normal ξ).apply_of_isSuccLimit hzlim]
        refine Ordinal.iSup_le fun u => ?_
        obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp u.2
        calc T ξ u.1 ≤ T ξ (g^[k] (y + 1)) := (T_normal ξ).monotone hk.le
          _ ≤ ⨆ ξ' : Set.Iio l, T ξ'.1 (g^[k] (y + 1)) :=
              Ordinal.le_iSup (fun ξ' : Set.Iio l => T ξ'.1 (g^[k] (y + 1))) ⟨ξ, hξ⟩
          _ ≤ g (g^[k] (y + 1)) := (lt_add_one _).le
          _ = g^[k + 1] (y + 1) := (Function.iterate_succ_apply' g k (y + 1)).symm
          _ ≤ z := Ordinal.le_iSup (fun n : ℕ => g^[n] (y + 1)) (k + 1)
      exact ⟨z, hzΩ, hyz, hmem⟩
    induction x using Ordinal.limitRecOn with
    | zero =>
      obtain ⟨z, hzΩ, _, ⟨w, hw⟩⟩ := hstep 0 (omega_pos 1)
      calc T l 0 ≤ T l w := (T_normal l).monotone (zero_le (a := w))
        _ = z := hw
        _ < Ω := hzΩ
    | add_one u ihu =>
      have hu : u < Ω := (lt_add_one u).trans hx
      obtain ⟨z, hzΩ, hlt, ⟨w, hw⟩⟩ := hstep (T l u) (ihu hu)
      have hlt_u : u < w := (T_normal l).strictMono.lt_iff_lt.mp (hw.symm ▸ hlt)
      calc T l (u + 1) ≤ T l w := (T_normal l).monotone (add_one_le_of_lt hlt_u)
        _ = z := hw
        _ < Ω := hzΩ
    | limit m hm ihm =>
      rw [(T_normal l).apply_of_isSuccLimit hm]
      haveI : Countable (Set.Iio m) := by
        apply Cardinal.mk_le_aleph0_iff.mp
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
        exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hx)
      exact iSup_lt_Omega_of_countable fun u => ihm u.1 u.2 (u.2.trans hx)

theorem Q_zero : Q 0 = Ω := by
  rw [Q, add_zero]
  exact deriv_Omega_of_lt_Omega T_diag_normal (fun α hα => T_lt_Omega α hα 0 (omega_pos 1))

/-- Iterating `mu (C_iter 7 seed)` reaches `deriv Q 0` inside `dy nu mu 3 seed .z` (`2 ^ 3 = 8`). -/
theorem dy_nu_mu_3_strongAllQ_deriv_Q :
    StrongAllQ (deriv Q 0) (dy nu mu 3 seed .z) := by
  let seq : ℕ → O := Nat.rec 0 (fun _ x => x + Q x)
  have hmono : ∀ {j m : ℕ}, j ≤ m → Q (seq j) ≤ Q (seq m) := by
    intro j m h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (Q_normal.monotone le_self_add)
  have hiter_le (k : ℕ) : Q^[k] 0 ≤ Q (seq k) := by
    induction k with
    | zero => exact zero_le (a := Q (seq 0))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Q_normal.monotone (ih.trans le_add_self)
  have hstart : univDQ.R 0 (Q (seq 0)) (one .z) := by
    change univDQ.R 0 (Q 0) (one .z)
    rw [Q_zero]
    exact startAllQ
  have aux (k : ℕ) : ∃ H, univDQ.R 0 (Q (seq k)) H ∧ H ((mu (C_iter 7 seed))^[k] .z) := by
    induction k with
    | zero => exact ⟨one .z, hstart, rfl⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestQ interpΦQ_Q Q_E le_rfl C7_seed_woodTestQ_Q hr
      refine ⟨_, hr', ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu (C_iter 7 seed))^[k] .z, hh, C_iter 7 seed, rfl, rfl⟩
  have sub (n : ℕ) : Part univDQ.r univDQ.R (one (dy nu mu 3 seed .z)) 0 (Q (seq (2 ^ n))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ rfl
    refine ⟨(mu (C_iter 7 seed))^[2 ^ n] .z, hh, ?_⟩
    have hb1 : Branch x ((mu (C_iter 7 seed))^[2 ^ n] .z) (wood (mu (C_iter 7 seed)) .z .z) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have hb2 : Branch x (wood (mu (C_iter 7 seed)) .z .z) (mu (mu (C_iter 7 seed)) .z) :=
      mu_ge_wood_zero x (mu (C_iter 7 seed)) .z
    have hb3 : Branch x (mu (mu (C_iter 7 seed)) .z) (C_iter 1 (C_iter 7 seed) .z) :=
      C_double_le_succ 0 x (C_iter 7 seed) .z
    have hb4 : Branch x (C_iter 1 (C_iter 7 seed) .z) (C_iter 7 (C_iter 7 seed) .z) :=
      C_iter_le_of_le (by omega : 1 ≤ 7) x (C_iter 7 seed) .z
    have hb5 : Branch x (C_iter 7 (C_iter 7 seed) .z) (C_iter 8 seed .z) :=
      C_double_le_succ 7 x seed .z
    have heq : C_iter 8 seed .z = dy nu mu 3 seed .z := rfl
    rw [heq] at hb5
    exact chain hb1 (chain hb2 (chain hb3 (chain hb4 hb5)))
  have hL_fix : Q (⨆ n : ℕ, Q^[n] 0) = ⨆ n : ℕ, Q^[n] 0 := by
    refine le_antisymm ?_ (Q_normal.strictMono.id_le _)
    rw [Q_normal.map_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    rw [← Function.iterate_succ_apply' Q n 0]
    exact Ordinal.le_iSup (fun n : ℕ => Q^[n] 0) (n + 1)
  have hderiv_le : deriv Q 0 ≤ ⨆ n : ℕ, Q^[n] 0 := by
    obtain ⟨z, hz⟩ := mem_range_deriv_of_fp Q_normal hL_fix
    rw [← hz]; exact (isNormal_deriv Q).monotone (zero_le (a := z))
  have hjoin : univDQ.R 0 (⨆ n : ℕ, Q^[n] 0) (one (dy nu mu 3 seed .z)) := by
    refine univDQ.join ⟨0, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
    exact ⟨0, qa, _, hk.trans_le ((hiter_le k).trans (hmono Nat.lt_two_pow_self.le)), sub k⟩
  exact univDQ.weaken hjoin le_rfl hderiv_le

/-! ## Section 6: Headline Unconditional Lower Bounds on `BOCutSeries.gain 2` -/

theorem gain2_ge_psiQ_deriv_Q : psiQ (deriv Q 0) 0 ≤ BOCutSeries.gain 2 :=
  strongAllQ_dy_nu_mu_to_gain2 dy_nu_mu_3_strongAllQ_deriv_Q

theorem deriv_gammaΩ_le_vebTΩ_1_1_1 : deriv gammaΩ 0 ≤ vebTΩ 1 1 1 := by
  have hfix : gammaΩ (vebTΩ 1 1 1) = vebTΩ 1 1 1 := by
    rw [← TΩ_one_eq_gammaΩ, TΩ, vebTΩ]
    have hgt : Ω < veblenWith (T 1) 1 (Ω + 1) := vebTΩ_gt_Omega_of_pos 1 1 zero_lt_one
    have hadd : Ω + veblenWith (T 1) 1 (Ω + 1) = veblenWith (T 1) 1 (Ω + 1) :=
      add_eq_of_lt_of_E (vebTΩ_E 1 1 1) hgt
    rw [hadd]
    have h1 : veblenWith (T 1) 0 (veblenWith (T 1) 1 (Ω + 1)) = veblenWith (T 1) 1 (Ω + 1) :=
      veblenWith_veblenWith_of_lt (T_normal 1) zero_lt_one (Ω + 1)
    rwa [veblenWith_zero] at h1
  obtain ⟨z, hz⟩ := mem_range_deriv_of_fp gammaΩ_normal hfix
  rw [← hz]; exact (isNormal_deriv gammaΩ).monotone (zero_le (a := z))

theorem vebTΩ_1_1_1_lt_TΩ_2_1 : vebTΩ 1 1 1 < TΩ 2 1 := by
  rw [vebTΩ, TΩ]
  have hlt : Ω + 1 < T 2 (Ω + 1) :=
    (isSuccLimit_of_E (T_E 2 (Ω + 1))).add_one_lt
      ((lt_add_one Ω).trans_le ((T_normal 2).strictMono.id_le (Ω + 1)))
  have h1lt : (1 : O) < T 2 (Ω + 1) :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans ((lt_add_one Ω).trans hlt)
  calc veblenWith (T 1) 1 (Ω + 1)
      < veblenWith (T 1) 1 (T 2 (Ω + 1)) := (veblenWith_T_normal 1 1).strictMono hlt
    _ = T 2 (Ω + 1) := T_fix_veblenWith_of_lt (by norm_num : (1 : O) < 2) h1lt

theorem TΩ_strictMono_layer {α β : O} (h : α < β) : TΩ α 1 < TΩ β 1 := by
  rw [TΩ, TΩ]
  have hlt : Ω + 1 < T β (Ω + 1) :=
    (isSuccLimit_of_E (T_E β (Ω + 1))).add_one_lt
      ((lt_add_one Ω).trans_le ((T_normal β).strictMono.id_le (Ω + 1)))
  calc T α (Ω + 1) < T α (T β (Ω + 1)) := (T_normal α).strictMono hlt
    _ = T β (Ω + 1) := T_fix_of_lt h (Ω + 1)

theorem iSup_TΩ_nat_le_TΩ_omega : (⨆ n : ℕ, TΩ (n : O) 1) ≤ TΩ ω 1 :=
  Ordinal.iSup_le fun n => (TΩ_strictMono_layer (Ordinal.natCast_lt_omega0 n)).le

theorem TΩ_Omega_one_lt_Q_one : TΩ Ω 1 < Q 1 := by
  rw [TΩ]
  have hΩlt : Ω < Q 1 := Q_gt_Omega_of_pos zero_lt_one
  have h1lt : Ω + 1 < Q 1 := (isSuccLimit_of_E (Q_E 1)).add_one_lt hΩlt
  calc T Ω (Ω + 1) < T Ω (Q 1) := (T_normal Ω).strictMono h1lt
    _ = Q 1 := Q_fix_T hΩlt

theorem Q_one_lt_Q_Q_one : Q 1 < Q (Q 1) := by
  apply Q_normal.strictMono
  exact (one_lt_omega0.trans omega0_lt_omega_one).trans (Q_gt_Omega_of_pos zero_lt_one)

theorem Q_Q_one_lt_deriv_Q : Q (Q 1) < deriv Q 0 := by
  have hlt : 1 < deriv Q 0 := by
    calc (1 : O) < Ω := one_lt_omega0.trans omega0_lt_omega_one
      _ = Q 0 := Q_zero.symm
      _ ≤ Q (deriv Q 0) := Q_normal.monotone (zero_le (a := _))
      _ = deriv Q 0 := deriv_fp Q_normal 0
  have h1 : Q 1 < deriv Q 0 := by
    rw [← deriv_fp Q_normal 0]; exact Q_normal.strictMono hlt
  rw [← deriv_fp Q_normal 0]; exact Q_normal.strictMono h1

theorem gain2_ge_psiQ_Q_one : psiQ (Q 1) 0 ≤ BOCutSeries.gain 2 :=
  (psiQ_mono_left (Q_one_lt_Q_Q_one.trans Q_Q_one_lt_deriv_Q).le (omega_pos 1)).trans gain2_ge_psiQ_deriv_Q

theorem gain2_ge_psiQ_TΩ_Omega_one : psiQ (TΩ Ω 1) 0 ≤ BOCutSeries.gain 2 :=
  (psiQ_mono_left TΩ_Omega_one_lt_Q_one.le (omega_pos 1)).trans gain2_ge_psiQ_Q_one

/-- Complete unconditional strict calibration chain for `BOCutSeries.gain 2`, surpassing
`Gain2VeblenCollapse` (`psiV (deriv gammaΩ 0) 0`) and finite-layer ternary Veblen
(`TΩ n 1` / `TΩ ω 1`) through transfinite ternary Veblen (`TΩ Ω 1` = `φ(Ω, 0, Ω + 1)`)
and quaternary Veblen (`Q 1` = `φ(1, 0, 0, Ω + 1)` and `deriv Q 0`). -/
theorem gain2_transfinite_bark_strict_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (band Ω) 0 ∧
    psiV (band Ω) 0 < psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 ≤ psiQ (deriv gammaΩ 0) 0 ∧
    psiQ (deriv gammaΩ 0) 0 < psiQ (TΩ 2 1) 0 ∧
    psiQ (TΩ 2 1) 0 < psiQ (TΩ ω 1) 0 ∧
    psiQ (TΩ ω 1) 0 < psiQ (TΩ Ω 1) 0 ∧
    psiQ (TΩ Ω 1) 0 < psiQ (Q 1) 0 ∧
    psiQ (Q 1) 0 < psiQ (Q (Q 1)) 0 ∧
    psiQ (Q (Q 1)) 0 < psiQ (deriv Q 0) 0 ∧
    psiQ (deriv Q 0) 0 ≤ BOCutSeries.gain 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ := gain2_strict_landmark_chain
  have hband_lt_deriv : psiV (band Ω) 0 < psiV (deriv gammaΩ 0) 0 :=
    h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10))))))
  refine ⟨h1, h2, hband_lt_deriv, psiV_le_psiQ _ (omega_pos 1), ?_, ?_, ?_, ?_, ?_, ?_,
    gain2_ge_psiQ_deriv_Q⟩
  · exact (psiQ_mono_left deriv_gammaΩ_le_vebTΩ_1_1_1 (omega_pos 1)).trans_lt
      (psiQ_strictMono_of_hull (omega_pos 1) vebTΩ_1_1_1_lt_TΩ_2_1 (.vebT .one .one .one))
  · exact psiQ_strictMono_of_hull (omega_pos 1)
      (TΩ_strictMono_layer (Ordinal.natCast_lt_omega0 2)) (.tΩ (.nat 2) .one)
  · exact psiQ_strictMono_of_hull (omega_pos 1)
      (TΩ_strictMono_layer omega0_lt_omega_one) (.tΩ .omega .one)
  · exact psiQ_strictMono_of_hull (omega_pos 1)
      TΩ_Omega_one_lt_Q_one (.tΩ .top .one)
  · exact psiQ_strictMono_of_hull (omega_pos 1)
      Q_one_lt_Q_Q_one (.q .one)
  · exact psiQ_strictMono_of_hull (omega_pos 1)
      Q_Q_one_lt_deriv_Q (.q (.q .one))

#print axioms gain2_ge_psiQ_TΩ_Omega_one
#print axioms gain2_ge_psiQ_Q_one
#print axioms gain2_ge_psiQ_deriv_Q
#print axioms gain2_transfinite_bark_strict_chain

end LogicUnity.CrossRepo.Gain2TransfiniteBarkCollapse
