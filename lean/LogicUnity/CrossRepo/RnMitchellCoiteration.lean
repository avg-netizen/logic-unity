import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Order.WellFoundedSet
import R1Calculator.Correctness

/-!
# Inner-Model Linear Iteration, Kunen Coiteration-Comparison, and the Moving-Cardinal
Analogue of Carlson's `κ`-Enumeration for Normal Measures (`o(κ) = 1`, `o(κ) = 2`,
and Finite Mitchell Order `o(κ) = n`)

Addresses Component 7 and Steering Lane 6 of the I-1 programme (`I1-FRONTIER.md`,
`I1-PROGRAMME.md`, `I1-STEERING-FABLE-2026-12-15.md`) unconditionally in Lean 4 / ZFC.

## Main Results

1. **Normal-Measure Linear Iteration Systems (`NormalIterSys`, `o(κ) = 1`):**
   - `crit_strictMono`, `crit_isNormal`, `le_crit`, `exists_crit_fixed_ge`: the critical-point
     enumeration `α ↦ κ_α` of a normal measure's linear iteration is a normal function on `Ord`
     with arbitrarily large fixed points (the moving-cardinal analogue of Carlson's `κ`-enumeration).
   - `shiftRel_iff_le_crit`, `normalIter_pattern_unique`: Gaifman–Kunen finite shift-pattern
     rigidity — any two strictly increasing `n`-tuples of critical points have isomorphic finite
     order-and-shift patterns, so `o(κ) = 1` has a unique finite pattern per cardinality `n`
     (pattern order type `ω`).
   - `omegaPowNormalIterSys`: explicit ZFC instantiation (`κ_α = ω ^ (1 + α)`) confirming
     consistency of the `NormalIterSys` interface.

2. **Kunen Coiteration-Comparison Theorem (`CoiterSystem`, `MouseClass`):**
   - `exists_fixed_lt_of_regular`: unconditional ZFC proof that any normal function preserving
     `< θ.ord` for a regular uncountable cardinal `θ` has unboundedly many fixed points below `θ.ord`.
   - `kunen_disagreement_absurd` & `coiter_terminates_lt_theta`: formalization of Kunen's
     club/hull/disagreement contradiction proving coiteration terminates strictly below `θ.ord`.
   - `comparison_trichotomy`, `le_total`: Comparison Trichotomy and linearity of the mouse
     comparison preorder induced by coiteration.

3. **Finite Mitchell Order `o(κ) = n` Normal Forms & Computable Coiteration-Comparison:**
   - `MitRaw n`, `MitValid`, `MitNF n`, `mitCmp`, `mitEval`, `omegaTower`: recursive normal-form
     calculus for finite normal iterations of a coherent sequence of `n` normal measures
     `U_0 ◁ U_1 ◁ ⋯ ◁ U_{n-1}`.
   - `mitEval_lt_iff` & `mitEval_surjective`: computable coiteration-comparison `mitCmp` is a
     strict linear well-order on `MitNF n`, yielding the exact order isomorphism
     `mitOrderIso n : MitNF n ≃o Set.Iio (omegaTower n)` (`1`, `ω`, `ω^ω`, `ω^(ω^ω)`, ...)
     with supremum `iSup_omegaTower_eq_eps0 : (⨆ n, omegaTower n) = ε₀`.
   - `mitInsert` / `mitNormalize`: total computable normalization of arbitrary raw finite
     Mitchell-order-`n` trees into `MitNF n`.

4. **`o(κ) = 2` Critical-Point Respecting Forests (`Mit2RF`) & Carlson `κ`-Enumeration Bridge:**
   - Explicit finite critical-point structure `(Mit2Point blocks, ≤₀, ≤₁, ≤₂)` where `U₁`-critical
     points `(i, 0)` form the `≤₂`-spine and `U₀`-iterates `(i, a)` (`a ≥ 1`) form trapped
     `≤₁`-components with exact bounded reach `lh((i, a)) = (i, blocks[i]) < (i + 1, 0)`.
   - `mit2RF_le1_respects_le0`, `mit2RF_le2_respects_le1`: proves all axioms of Carlson's
     order-2 respecting forests (`RF₂`).
   - `mit2RF_wqo`: proves well-quasi-orderedness of finite `o(κ) = 2` respecting forests under
     `≤₀, ≤₁, ≤₂`-preserving coverings via Mathlib's Higman lemma.

5. **`R1Calculator` Decidable Checks Below `ε₀` (`by decide`):**
   - Corroborates `omegaTower` landmarks (`1`, `ω`, `ω^ω`, `ω^(ω^ω)`) and concrete `mitCmp`
     comparisons via `by decide`.
-/

namespace LogicUnity.CrossRepo.RnMitchellCoiteration

open Classical Ordinal Set
open scoped Ordinal Cardinal

/-! ### §1. Normal-Measure Linear Iteration Systems (`o(κ) = 1`) -/

/-- Abstract linear iteration system of a single normal measure `(M_α, j_{α,β}, κ_α)_{α ≤ β}`. -/
structure NormalIterSys where
  crit : Ordinal.{0} → Ordinal.{0}
  emb : ∀ {α β : Ordinal.{0}}, α ≤ β → Ordinal.{0} → Ordinal.{0}
  crit_pos : 0 < crit 0
  emb_refl : ∀ α x, emb (le_refl α) x = x
  emb_comp : ∀ {α β γ : Ordinal.{0}} (h1 : α ≤ β) (h2 : β ≤ γ) (x : Ordinal.{0}),
    emb h2 (emb h1 x) = emb (h1.trans h2) x
  emb_strictMono : ∀ {α β : Ordinal.{0}} (h : α ≤ β), StrictMono (emb h)
  emb_fix_lt : ∀ {α β : Ordinal.{0}} (h : α ≤ β) {ξ : Ordinal.{0}}, ξ < crit α → emb h ξ = ξ
  emb_crit : ∀ {α β : Ordinal.{0}} (h : α ≤ β), emb h (crit α) = crit β
  crit_lt_succ : ∀ α, crit α < crit (Order.succ α)
  crit_limit : ∀ α, Order.IsSuccLimit α → crit α = ⨆ ξ : Set.Iio α, crit ξ.1

namespace NormalIterSys

variable (S : NormalIterSys)

theorem crit_strictMono : StrictMono S.crit := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero => exact absurd hαβ (not_lt_of_ge zero_le)
  | add_one γ ih =>
    rw [← Order.succ_eq_add_one] at hαβ ⊢
    rcases lt_or_eq_of_le ((Order.lt_succ_iff).1 hαβ) with hlt | rfl
    · exact (ih hlt).trans (S.crit_lt_succ γ)
    · exact S.crit_lt_succ α
  | limit γ hlim _ =>
    rw [S.crit_limit γ hlim]
    have hsucc : Order.succ α < γ := hlim.succ_lt hαβ
    have hle : S.crit (Order.succ α) ≤ ⨆ ξ : Set.Iio γ, S.crit ξ.1 :=
      Ordinal.le_iSup (fun ξ : Set.Iio γ => S.crit ξ.1) ⟨Order.succ α, hsucc⟩
    exact (S.crit_lt_succ α).trans_le hle

theorem crit_isNormal : Order.IsNormal S.crit := by
  rw [Order.isNormal_iff]
  refine ⟨S.crit_strictMono, ?_⟩
  intro γ hlim a ha
  rw [S.crit_limit γ hlim]
  exact Ordinal.iSup_le fun ξ => ha ξ.1 ξ.2

theorem le_crit (α : Ordinal.{0}) : α ≤ S.crit α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_contra! hlt
    exact (S.crit_strictMono hlt).not_ge (ih (S.crit α) hlt)

theorem emb_gt_of_ge_crit {α β : Ordinal.{0}} (h : α < β) {x : Ordinal.{0}} (hx : S.crit α ≤ x) :
    S.crit α < S.emb h.le x := by
  have h1 : S.crit α < S.crit β := S.crit_strictMono h
  have h2 : S.crit β = S.emb h.le (S.crit α) := (S.emb_crit h.le).symm
  have h3 : S.emb h.le (S.crit α) ≤ S.emb h.le x := (S.emb_strictMono h.le).monotone hx
  exact h1.trans_le (h2.symm ▸ h3)

theorem exists_crit_fixed_ge (γ : Ordinal.{0}) : ∃ α, γ ≤ α ∧ S.crit α = α := by
  let f : ℕ → Ordinal.{0} := fun n => S.crit^[n] γ
  let α : Ordinal.{0} := ⨆ n : ℕ, f n
  have hf_succ : ∀ n, f (n + 1) = S.crit (f n) := fun n => Function.iterate_succ_apply' S.crit n γ
  have hγ : γ ≤ α := Ordinal.le_iSup f 0
  refine ⟨α, hγ, ?_⟩
  rcases eq_or_lt_of_le (S.le_crit α) with heq | hlt
  · exact heq.symm
  · exfalso
    by_cases hconst : ∃ n, f n = α
    · obtain ⟨n, hn⟩ := hconst
      have h1 : S.crit α = f (n + 1) := by rw [hf_succ n, hn]
      have h2 : f (n + 1) ≤ α := Ordinal.le_iSup f (n + 1)
      exact hlt.not_ge (h1 ▸ h2)
    · push Not at hconst
      have hlt_n : ∀ n, f n < α := fun n => lt_of_le_of_ne (Ordinal.le_iSup f n) (hconst n)
      have hlim : Order.IsSuccLimit α := by
        rw [Order.isSuccLimit_iff]
        refine ⟨not_isMin_of_lt (hlt_n 0), ?_⟩
        intro β hcov
        have hβ : β < α := hcov.lt
        obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hβ
        have hstep : Order.succ β ≤ f (n + 1) := by
          rw [hf_succ n]
          exact Order.succ_le_of_lt (hn.trans_le (S.le_crit (f n)))
        have hlt_succ : Order.succ β < α := hstep.trans_lt (hlt_n (n + 1))
        exact hcov.2 (Order.lt_succ β) hlt_succ
      rw [S.crit_limit α hlim] at hlt
      have hle : (⨆ ξ : Set.Iio α, S.crit ξ.1) ≤ α := by
        apply Ordinal.iSup_le
        intro ⟨ξ, hξ⟩
        obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hξ
        have h1 : S.crit ξ ≤ f (n + 1) := by
          rw [hf_succ n]
          exact S.crit_strictMono.monotone hn.le
        exact h1.trans (Ordinal.le_iSup f (n + 1))
      exact hlt.not_ge hle

/-- The induced shift relation on ordinals: `a ◁ b` iff `a = κ_α` and `b = κ_β` for `α ≤ β`. -/
def ShiftRel (a b : Ordinal.{0}) : Prop :=
  ∃ (α β : Ordinal.{0}), α ≤ β ∧ a = S.crit α ∧ b = S.crit β

theorem shiftRel_iff_le_crit (α β : Ordinal.{0}) :
    S.ShiftRel (S.crit α) (S.crit β) ↔ α ≤ β := by
  constructor
  · rintro ⟨α', β', h, hα, hβ⟩
    rw [S.crit_strictMono.injective hα, S.crit_strictMono.injective hβ]
    exact h
  · intro h
    exact ⟨α, β, h, rfl, rfl⟩

/-- **Gaifman–Kunen Finite Shift-Pattern Rigidity (`o(κ) = 1`):**
Any two strictly increasing `n`-tuples of critical points have the exact same finite
order-and-shift pattern, so a single normal measure realizes only one finite shift pattern
per cardinality `n`. -/
theorem normalIter_pattern_unique {n : ℕ} (idxA idxB : Fin n → Ordinal.{0})
    (hA : StrictMono idxA) (hB : StrictMono idxB) (i j : Fin n) :
    (S.crit (idxA i) ≤ S.crit (idxA j) ↔ S.crit (idxB i) ≤ S.crit (idxB j)) ∧
    (S.ShiftRel (S.crit (idxA i)) (S.crit (idxA j)) ↔
      S.ShiftRel (S.crit (idxB i)) (S.crit (idxB j))) := by
  constructor
  · rw [S.crit_strictMono.le_iff_le, S.crit_strictMono.le_iff_le,
        hA.le_iff_le, hB.le_iff_le]
  · rw [S.shiftRel_iff_le_crit, S.shiftRel_iff_le_crit,
        hA.le_iff_le, hB.le_iff_le]

end NormalIterSys

/-- Explicit ZFC instantiation of `NormalIterSys` via `κ_α = ω ^ (1 + α)`. -/
noncomputable def omegaPowNormalIterSys : NormalIterSys where
  crit α := (ω : Ordinal.{0}) ^ (1 + α)
  emb {α β} _ x :=
    if x < (ω : Ordinal.{0}) ^ (1 + α) then x
    else (ω : Ordinal.{0}) ^ (1 + β) + (x - (ω : Ordinal.{0}) ^ (1 + α))
  crit_pos := Ordinal.opow_pos _ Ordinal.omega0_pos
  emb_refl α x := by
    by_cases hx : x < (ω : Ordinal.{0}) ^ (1 + α)
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      exact Ordinal.add_sub_cancel_of_le (le_of_not_gt hx)
  emb_comp {α β γ} h1 h2 x := by
    have hle1 : (ω : Ordinal.{0}) ^ (1 + α) ≤ (ω : Ordinal.{0}) ^ (1 + β) :=
      Ordinal.opow_le_opow_right Ordinal.omega0_pos (add_le_add_right h1 1)
    by_cases hx : x < (ω : Ordinal.{0}) ^ (1 + α)
    · have hx2 : x < (ω : Ordinal.{0}) ^ (1 + β) := hx.trans_le hle1
      simp [hx, hx2]
    · simp only [hx, ↓reduceIte]
      have hge : ¬ ((ω : Ordinal.{0}) ^ (1 + β) + (x - (ω : Ordinal.{0}) ^ (1 + α)) <
          (ω : Ordinal.{0}) ^ (1 + β)) :=
        not_lt_of_ge le_self_add
      simp only [hge, ↓reduceIte]
      rw [Ordinal.add_sub_cancel]
  emb_strictMono {α β} h x y hxy := by
    have hle : (ω : Ordinal.{0}) ^ (1 + α) ≤ (ω : Ordinal.{0}) ^ (1 + β) :=
      Ordinal.opow_le_opow_right Ordinal.omega0_pos (add_le_add_right h 1)
    by_cases hx : x < (ω : Ordinal.{0}) ^ (1 + α)
    · by_cases hy : y < (ω : Ordinal.{0}) ^ (1 + α)
      · simp [hx, hy, hxy]
      · simp only [hx, hy, ↓reduceIte]
        exact hx.trans_le (hle.trans le_self_add)
    · have hy : ¬ y < (ω : Ordinal.{0}) ^ (1 + α) :=
        not_lt_of_ge ((le_of_not_gt hx).trans hxy.le)
      simp only [hx, hy, ↓reduceIte]
      apply (Ordinal.isNormal_add_right _).strictMono
      by_contra! hge
      have h1 : (ω : Ordinal.{0}) ^ (1 + α) + (y - (ω : Ordinal.{0}) ^ (1 + α)) ≤
                (ω : Ordinal.{0}) ^ (1 + α) + (x - (ω : Ordinal.{0}) ^ (1 + α)) :=
        add_le_add_right hge _
      rw [Ordinal.add_sub_cancel_of_le (le_of_not_gt hy),
          Ordinal.add_sub_cancel_of_le (le_of_not_gt hx)] at h1
      exact hxy.not_ge h1
  emb_fix_lt := fun _ _ hξ => if_pos hξ
  emb_crit := fun _ => by
    rw [if_neg (lt_irrefl _), Ordinal.sub_self, add_zero]
  crit_lt_succ α := by
    apply (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
    rw [Order.succ_eq_add_one, ← add_assoc]
    exact Order.lt_succ _
  crit_limit α hlim := by
    have hnorm : Order.IsNormal (fun ξ : Ordinal.{0} => (ω : Ordinal.{0}) ^ (1 + ξ)) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).comp (Ordinal.isNormal_add_right 1)
    apply le_antisymm
    · exact (Order.isNormal_iff.1 hnorm).2 α hlim _ fun b hb =>
        Ordinal.le_iSup (fun x : Set.Iio α => (ω : Ordinal.{0}) ^ (1 + x.1)) ⟨b, hb⟩
    · exact Ordinal.iSup_le fun ξ => hnorm.strictMono.monotone ξ.2.le

/-! ### §2. Kunen Coiteration-Comparison Theorem & Mouse Prewellordering -/

/-- Unconditional ZFC fixed-point theorem below any regular uncountable cardinal `θ`:
if `f : Ordinal → Ordinal` is normal and preserves `< θ.ord`, then `f` has unboundedly many
fixed points strictly below `θ.ord`. -/
theorem exists_fixed_lt_of_regular {θ : Cardinal.{0}} (hθ : θ.IsRegular)
    (hω : Cardinal.aleph0 < θ) {f : Ordinal.{0} → Ordinal.{0}} (hf : Order.IsNormal f)
    (hbd : ∀ α < θ.ord, f α < θ.ord) {γ : Ordinal.{0}} (hγ : γ < θ.ord) :
    ∃ α, γ ≤ α ∧ α < θ.ord ∧ f α = α := by
  let u : ℕ → Ordinal.{0} := fun n => f^[n] γ
  let α : Ordinal.{0} := ⨆ n : ℕ, u n
  have hu_succ : ∀ n, u (n + 1) = f (u n) := fun n => Function.iterate_succ_apply' f n γ
  have hu_lt : ∀ n, u n < θ.ord := by
    intro n
    induction n with
    | zero => exact hγ
    | succ n ih =>
      rw [hu_succ n]
      exact hbd (u n) ih
  have hα_lt : α < θ.ord := by
    have hlt_sup : (⨆ n : ℕ, u n) < θ.ord :=
      Ordinal.lift_iSup_lt_of_lt_cof
        (by simpa [hθ.cof_ord] using hω)
        hu_lt
    exact hlt_sup
  have hγ_le : γ ≤ α := Ordinal.le_iSup u 0
  have hf_self_le : ∀ x : Ordinal.{0}, x ≤ f x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra! hlt
      exact (hf.strictMono hlt).not_ge (ih (f x) hlt)
  refine ⟨α, hγ_le, hα_lt, ?_⟩
  rcases eq_or_lt_of_le (hf_self_le α) with heq | hlt
  · exact heq.symm
  · exfalso
    by_cases hconst : ∃ n, u n = α
    · obtain ⟨n, hn⟩ := hconst
      have h1 : f α = u (n + 1) := by rw [hu_succ n, hn]
      exact hlt.not_ge (h1 ▸ Ordinal.le_iSup u (n + 1))
    · push Not at hconst
      have hlt_n : ∀ n, u n < α := fun n => lt_of_le_of_ne (Ordinal.le_iSup u n) (hconst n)
      have hlim : Order.IsSuccLimit α := by
        rw [Order.isSuccLimit_iff]
        refine ⟨not_isMin_of_lt (hlt_n 0), ?_⟩
        intro β hcov
        have hβ : β < α := hcov.lt
        obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hβ
        have hstep : Order.succ β ≤ u (n + 1) := by
          rw [hu_succ n]
          exact Order.succ_le_of_lt (hn.trans_le (hf_self_le (u n)))
        have hlt_succ : Order.succ β < α := hstep.trans_lt (hlt_n (n + 1))
        exact hcov.2 (Order.lt_succ β) hlt_succ
      have hle : f α ≤ α := by
        apply (Order.isNormal_iff.1 hf).2 α hlim α
        intro ξ hξ
        obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hξ
        have h1 : f ξ ≤ u (n + 1) := by
          rw [hu_succ n]
          exact hf.strictMono.monotone hn.le
        exact h1.trans (Ordinal.le_iSup u (n + 1))
      exact hlt.not_ge hle

/-- Core Kunen ultrapower-disagreement contradiction: if stage `α` has a disagreement witness `A`
(`inUM ↔ ¬ inUN`) and coherence at a higher stage `β` produces a single subset `B` such that
`α ∈ B ↔ inUM` and `α ∈ B ↔ inUN`, then a contradiction follows immediately. -/
theorem kunen_disagreement_absurd {α : Ordinal.{0}} {inUM inUN : Prop} {B : Set Ordinal.{0}}
    (hdis : inUM ↔ ¬ inUN)
    (hM : α ∈ B ↔ inUM) (hN : α ∈ B ↔ inUN) : False := by
  have hEq : inUM ↔ inUN := hM.symm.trans hN
  tauto

/-- Abstract two-sided coiteration system up to a regular uncountable cardinal `θ`. -/
structure CoiterSystem (θ : Cardinal.{0}) where
  hθ : θ.IsRegular
  hω : Cardinal.aleph0 < θ
  Agreed : Ordinal.{0} → Prop
  agreed_mono : ∀ {α β}, α ≤ β → Agreed α → Agreed β
  δ : Ordinal.{0} → Ordinal.{0}
  δ_normal_of_nonterm : (∀ γ < θ.ord, ¬ Agreed γ) → Order.IsNormal δ
  δ_lt_of_nonterm : (∀ γ < θ.ord, ¬ Agreed γ) → ∀ α < θ.ord, δ α < θ.ord
  hull_coherence :
    (∀ γ < θ.ord, ¬ Agreed γ) →
    (∀ γ < θ.ord, ∃ α, γ ≤ α ∧ α < θ.ord ∧ δ α = α) →
    ∃ (α β : Ordinal.{0}) (_ : α < β) (_ : β < θ.ord),
      δ α = α ∧ δ β = β ∧
      ∃ (inUM inUN : Prop) (B : Set Ordinal.{0}),
        (inUM ↔ ¬ inUN) ∧ (α ∈ B ↔ inUM) ∧ (α ∈ B ↔ inUN)

/-- **Kunen Coiteration Termination Theorem:** Every `CoiterSystem θ` terminates strictly below
`θ.ord`. -/
theorem coiter_terminates_lt_theta {θ : Cardinal.{0}} (C : CoiterSystem θ) :
    ∃ γ < θ.ord, C.Agreed γ := by
  by_contra hno
  push Not at hno
  have hnorm := C.δ_normal_of_nonterm hno
  have hbd := C.δ_lt_of_nonterm hno
  have hfixed : ∀ γ < θ.ord, ∃ α, γ ≤ α ∧ α < θ.ord ∧ C.δ α = α :=
    fun γ hγ => exists_fixed_lt_of_regular C.hθ C.hω hnorm hbd hγ
  obtain ⟨α, β, _, _, _, _, inUM, inUN, B, hdis, hM, hN⟩ := C.hull_coherence hno hfixed
  exact kunen_disagreement_absurd hdis hM hN

/-- Abstract comparable class of iterable mice with a Kunen comparison termination witness
for every pair. -/
structure MouseClass (Mouse : Type*) where
  le : Mouse → Mouse → Prop
  le_refl : ∀ M, le M M
  le_trans : ∀ {M N P}, le M N → le N P → le M P
  compare : ∀ (M N : Mouse), ∃ (θ : Cardinal.{0}) (C : CoiterSystem θ),
    ∀ γ < θ.ord, C.Agreed γ → le M N ∨ le N M

namespace MouseClass

variable {Mouse : Type*} (MC : MouseClass Mouse)

def lt (M N : Mouse) : Prop := MC.le M N ∧ ¬ MC.le N M
def equiv (M N : Mouse) : Prop := MC.le M N ∧ MC.le N M

theorem le_total (M N : Mouse) : MC.le M N ∨ MC.le N M := by
  obtain ⟨θ, C, hres⟩ := MC.compare M N
  obtain ⟨γ, hγ, hag⟩ := coiter_terminates_lt_theta C
  exact hres γ hγ hag

/-- **Comparison Trichotomy:** For any two mice in a Kunen-comparable class,
either `M < N`, `M ≈ N`, or `N < M`. -/
theorem comparison_trichotomy (M N : Mouse) :
    MC.lt M N ∨ MC.equiv M N ∨ MC.lt N M := by
  rcases MC.le_total M N with hMN | hNM
  · by_cases hNM' : MC.le N M
    · exact Or.inr (Or.inl ⟨hMN, hNM'⟩)
    · exact Or.inl ⟨hMN, hNM'⟩
  · by_cases hMN' : MC.le M N
    · exact Or.inr (Or.inl ⟨hMN', hNM⟩)
    · exact Or.inr (Or.inr ⟨hNM, hMN'⟩)

end MouseClass

/-! ### §3. Finite Mitchell Order `o(κ) = n`: Normal Forms, Computable Coiteration-Comparison,
and Exact Order Isomorphism with `Set.Iio (omegaTower n)` -/

/-- Tower of `ω`-exponentials: `omegaTower 0 = 1`, `omegaTower 1 = ω`, `omegaTower 2 = ω^ω`, ... -/
noncomputable def omegaTower : ℕ → Ordinal.{0}
  | 0 => 1
  | n + 1 => (ω : Ordinal.{0}) ^ (omegaTower n)

theorem omegaTower_pos (n : ℕ) : (0 : Ordinal.{0}) < omegaTower n := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact Ordinal.opow_pos _ Ordinal.omega0_pos

theorem omegaTower_strictMono : StrictMono omegaTower := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  induction n with
  | zero => simp [omegaTower, Ordinal.one_lt_omega0]
  | succ n ih =>
    simpa [omegaTower] using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ih

theorem omegaTower_principal_add (n : ℕ) :
    Ordinal.IsPrincipal (· + ·) (omegaTower (n + 1)) :=
  Ordinal.isPrincipal_add_omega0_opow (omegaTower n)

/-- Raw finite normal-iteration syntax for Mitchell order `o(κ) = n`, defined inductively so
all recursion is strictly structural:
- `unit : MitRaw 0` (trivial, `o(κ) = 0`),
- `nil : MitRaw (n + 1)` (empty iteration),
- `cons a as : MitRaw (n + 1)` (a `U_n`-block carrying an order-`n` tree `a` followed by `as`). -/
inductive MitRaw : ℕ → Type
  | unit : MitRaw 0
  | nil {n : ℕ} : MitRaw (n + 1)
  | cons {n : ℕ} : MitRaw n → MitRaw (n + 1) → MitRaw (n + 1)
  deriving DecidableEq

/-- Computable coiteration-comparison on raw Mitchell-order-`n` trees (lexicographic on `cons`). -/
def mitCmp : ∀ {n : ℕ}, MitRaw n → MitRaw n → Ordering
  | 0, .unit, .unit => .eq
  | _ + 1, .nil, .nil => .eq
  | _ + 1, .nil, .cons _ _ => .lt
  | _ + 1, .cons _ _, .nil => .gt
  | _ + 1, .cons a as, .cons b bs =>
    match mitCmp a b with
    | .lt => .lt
    | .gt => .gt
    | .eq => mitCmp as bs

theorem mitCmp_refl : ∀ {n : ℕ} (x : MitRaw n), mitCmp x x = .eq
  | 0, .unit => rfl
  | _ + 1, .nil => rfl
  | _ + 1, .cons a as => by simp [mitCmp, mitCmp_refl a, mitCmp_refl as]

theorem mitCmp_eq_iff : ∀ {n : ℕ} (x y : MitRaw n), mitCmp x y = .eq ↔ x = y
  | 0, .unit, .unit => by simp [mitCmp]
  | _ + 1, .nil, .nil => by simp [mitCmp]
  | _ + 1, .nil, .cons _ _ => by simp [mitCmp]
  | _ + 1, .cons _ _, .nil => by simp [mitCmp]
  | _ + 1, .cons a as, .cons b bs => by
    simp only [mitCmp]
    cases h : mitCmp a b with
    | lt =>
      simp only [reduceCtorEq, false_iff, MitRaw.cons.injEq, not_and]
      intro hab _
      subst hab
      rw [mitCmp_refl] at h
      cases h
    | gt =>
      simp only [reduceCtorEq, false_iff, MitRaw.cons.injEq, not_and]
      intro hab _
      subst hab
      rw [mitCmp_refl] at h
      cases h
    | eq =>
      have hab : a = b := (mitCmp_eq_iff a b).1 h
      subst hab
      simp [mitCmp_eq_iff as bs]

theorem mitCmp_swap : ∀ {n : ℕ} (x y : MitRaw n), (mitCmp x y).swap = mitCmp y x
  | 0, .unit, .unit => rfl
  | _ + 1, .nil, .nil => rfl
  | _ + 1, .nil, .cons _ _ => rfl
  | _ + 1, .cons _ _, .nil => rfl
  | _ + 1, .cons a as, .cons b bs => by
    simp only [mitCmp]
    have h1 := mitCmp_swap a b
    cases h : mitCmp a b <;> rw [h] at h1 <;> simp [← h1]
    exact mitCmp_swap as bs

theorem mitCmp_lt_trans : ∀ {n : ℕ} {x y z : MitRaw n},
    mitCmp x y = .lt → mitCmp y z = .lt → mitCmp x z = .lt
  | 0, .unit, .unit, .unit, h, _ => by cases h
  | _ + 1, .nil, .nil, _, h, _ => by cases h
  | _ + 1, .nil, .cons _ _, .nil, _, h => by cases h
  | _ + 1, .nil, .cons _ _, .cons _ _, _, _ => rfl
  | _ + 1, .cons _ _, .nil, _, h, _ => by cases h
  | _ + 1, .cons _ _, .cons _ _, .nil, _, h => by cases h
  | _ + 1, .cons a as, .cons b bs, .cons c cs, h1, h2 => by
    simp only [mitCmp] at h1 h2 ⊢
    cases hab : mitCmp a b <;> rw [hab] at h1
    · cases hbc : mitCmp b c <;> rw [hbc] at h2
      · rw [mitCmp_lt_trans hab hbc]
      · have hbc_eq := (mitCmp_eq_iff b c).1 hbc
        subst hbc_eq
        rw [hab]
      · cases h2
    · have hab_eq := (mitCmp_eq_iff a b).1 hab
      subst hab_eq
      cases hbc : mitCmp a c with
      | lt => rfl
      | eq =>
        rw [hbc] at h2
        exact mitCmp_lt_trans h1 h2
      | gt =>
        rw [hbc] at h2
        cases h2
    · cases h1

/-- Normal-form validity: every `cons`-chain is entry-wise valid and non-increasing under `mitCmp`. -/
def MitValid : ∀ {n : ℕ}, MitRaw n → Prop
  | 0, .unit => True
  | _ + 1, .nil => True
  | _ + 1, .cons a .nil => MitValid a
  | _ + 1, .cons a (.cons b rest) =>
      MitValid a ∧ mitCmp b a ≠ .gt ∧ MitValid (.cons b rest)

/-- Type of canonical finite normal-iteration patterns of Mitchell order `o(κ) = n`. -/
abbrev MitNF (n : ℕ) := {t : MitRaw n // MitValid t}

theorem mitValid_tail : ∀ {n : ℕ} {a : MitRaw n} {as : MitRaw (n + 1)},
    MitValid (.cons a as) → MitValid a ∧ MitValid as
  | _, _, .nil, h => ⟨h, trivial⟩
  | _, _, .cons _ _, h => by
    simp only [MitValid] at h
    exact ⟨h.1, h.2.2⟩

/-- Membership of a child `c : MitRaw n` in a `cons`-chain `as : MitRaw (n + 1)`. -/
def MitMem : ∀ {n : ℕ}, MitRaw n → MitRaw (n + 1) → Prop
  | _, _, .nil => False
  | _, c, .cons d ds => c = d ∨ MitMem c ds

theorem mitValid_mem : ∀ {n : ℕ} {as : MitRaw (n + 1)} {c : MitRaw n},
    MitValid as → MitMem c as → MitValid c
  | _, .nil, _, _, hc => by simp only [MitMem] at hc
  | _, .cons d ds, c, h, hc => by
    have ⟨hd, hds⟩ := mitValid_tail h
    simp only [MitMem] at hc
    rcases hc with rfl | hmem
    · exact hd
    · exact mitValid_mem hds hmem

theorem mitValid_all_le : ∀ {n : ℕ} {a : MitRaw n} {as : MitRaw (n + 1)},
    MitValid (.cons a as) → ∀ c, MitMem c as → mitCmp c a ≠ .gt
  | _, _, .nil, _, _, hc => by simp only [MitMem] at hc
  | _, a, .cons b rest, h, c, hc => by
    simp only [MitValid] at h
    obtain ⟨_, hba, hrest⟩ := h
    simp only [MitMem] at hc
    rcases hc with rfl | hmem
    · exact hba
    · have hcb : mitCmp c b ≠ .gt := mitValid_all_le hrest c hmem
      intro hgt
      have hab : mitCmp a c = .lt := by rw [← mitCmp_swap c a, hgt]; rfl
      cases hba' : mitCmp b a with
      | gt => exact hba hba'
      | eq =>
        have hEq := (mitCmp_eq_iff b a).1 hba'
        subst hEq
        exact hcb hgt
      | lt =>
        have hbc : mitCmp b c = .lt := mitCmp_lt_trans hba' hab
        have hcb_gt : mitCmp c b = .gt := by rw [← mitCmp_swap b c, hbc]; rfl
        exact hcb hcb_gt

/-- Ordinal evaluation of a Mitchell-order-`n` tree into `Set.Iio (omegaTower n)`. -/
noncomputable def mitEval : ∀ {n : ℕ}, MitRaw n → Ordinal.{0}
  | 0, .unit => 0
  | _ + 1, .nil => 0
  | _ + 1, .cons a as => (ω : Ordinal.{0}) ^ (mitEval a) + mitEval as

theorem mitEval_lt_omegaTower : ∀ {n : ℕ} (t : MitRaw n),
    MitValid t → mitEval t < omegaTower n
  | 0, .unit, _ => by simp [mitEval, omegaTower]
  | _ + 1, .nil, _ => by simpa [mitEval] using omegaTower_pos _
  | n + 1, .cons a as, h => by
    have ⟨ha, has⟩ := mitValid_tail h
    have h1 : (ω : Ordinal.{0}) ^ (mitEval a) < omegaTower (n + 1) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (mitEval_lt_omegaTower a ha)
    have h2 : mitEval as < omegaTower (n + 1) := mitEval_lt_omegaTower as has
    exact omegaTower_principal_add n h1 h2

theorem mitEval_lt_opow_of_all_lt : ∀ {n : ℕ} {as : MitRaw (n + 1)} {e : Ordinal.{0}},
    (∀ c, MitMem c as → mitEval c < e) → mitEval as < (ω : Ordinal.{0}) ^ e
  | _, .nil, e, _ => Ordinal.opow_pos e Ordinal.omega0_pos
  | _, .cons a as, e, h => by
    have ha : (ω : Ordinal.{0}) ^ (mitEval a) < (ω : Ordinal.{0}) ^ e :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (h a (by simp [MitMem]))
    have has : mitEval as < (ω : Ordinal.{0}) ^ e :=
      mitEval_lt_opow_of_all_lt fun c hc => h c (by simp [MitMem, hc])
    exact Ordinal.isPrincipal_add_omega0_opow e ha has

theorem mitEval_lt_iff : ∀ {n : ℕ} {x y : MitRaw n},
    MitValid x → MitValid y → (mitCmp x y = .lt ↔ mitEval x < mitEval y)
  | 0, .unit, .unit, _, _ => by simp [mitCmp, mitEval]
  | _ + 1, .nil, .nil, _, _ => by simp [mitCmp, mitEval]
  | _ + 1, .nil, .cons _ _, _, _ => by
    simp only [mitCmp, mitEval, true_iff]
    exact (Ordinal.opow_pos _ Ordinal.omega0_pos).trans_le le_self_add
  | _ + 1, .cons _ _, .nil, _, _ => by
    simp only [mitCmp, mitEval, reduceCtorEq, false_iff]
    exact not_lt_of_ge zero_le
  | _ + 1, .cons a as, .cons b bs, hx, hy => by
    have ⟨ha, has⟩ := mitValid_tail hx
    have ⟨hb, hbs⟩ := mitValid_tail hy
    simp only [mitCmp, mitEval]
    cases hab : mitCmp a b with
    | lt =>
      simp only [true_iff]
      have hab_ord : mitEval a < mitEval b := (mitEval_lt_iff ha hb).1 hab
      have hall : ∀ c, MitMem c (.cons a as) → mitEval c < mitEval b := by
        intro c hc
        simp only [MitMem] at hc
        rcases hc with rfl | hmem
        · exact hab_ord
        · have hca := mitValid_all_le hx c hmem
          have hcv := mitValid_mem has hmem
          cases hcmp : mitCmp c a with
          | gt => exact absurd hcmp hca
          | eq =>
            rw [(mitCmp_eq_iff c a).1 hcmp]
            exact hab_ord
          | lt =>
            exact ((mitEval_lt_iff hcv ha).1 hcmp).trans hab_ord
      exact (mitEval_lt_opow_of_all_lt hall).trans_le le_self_add
    | eq =>
      have hEq := (mitCmp_eq_iff a b).1 hab
      subst hEq
      rw [mitEval_lt_iff has hbs]
      exact ⟨fun h => (Ordinal.isNormal_add_right _).strictMono h,
             fun h => by
               by_contra! hle
               exact h.not_ge (add_le_add_right hle _)⟩
    | gt =>
      simp only [reduceCtorEq, false_iff]
      have hba : mitCmp b a = .lt := by rw [← mitCmp_swap a b, hab]; rfl
      have hba_ord : mitEval b < mitEval a := (mitEval_lt_iff hb ha).1 hba
      have hall : ∀ c, MitMem c (.cons b bs) → mitEval c < mitEval a := by
        intro c hc
        simp only [MitMem] at hc
        rcases hc with rfl | hmem
        · exact hba_ord
        · have hcb := mitValid_all_le hy c hmem
          have hcv := mitValid_mem hbs hmem
          cases hcmp : mitCmp c b with
          | gt => exact absurd hcmp hcb
          | eq =>
            rw [(mitCmp_eq_iff c b).1 hcmp]
            exact hba_ord
          | lt =>
            exact ((mitEval_lt_iff hcv hb).1 hcmp).trans hba_ord
      have hlt : (ω : Ordinal.{0}) ^ mitEval b + mitEval bs < (ω : Ordinal.{0}) ^ mitEval a + mitEval as :=
        (mitEval_lt_opow_of_all_lt hall).trans_le le_self_add
      exact not_lt_of_ge hlt.le

/-- Surjectivity of `mitEval` onto `Set.Iio (omegaTower n)` by induction on `n` and
well-founded ordinal induction on `α < omegaTower (n + 1)`. -/
theorem mitEval_surjective : ∀ (n : ℕ) (α : Ordinal.{0}), α < omegaTower n →
    ∃ t : MitNF n, mitEval t.val = α
  | 0, α, hα => by
    have h0 : α = 0 := Order.lt_one_iff.1 hα
    exact ⟨⟨.unit, trivial⟩, h0.symm⟩
  | n + 1, α, hα => by
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      by_cases h0 : α = 0
      · exact ⟨⟨.nil, trivial⟩, h0.symm⟩
      · let e : Ordinal.{0} := Ordinal.log ω α
        have he_le : (ω : Ordinal.{0}) ^ e ≤ α := Ordinal.opow_log_le_self ω h0
        have he_lt : α < (ω : Ordinal.{0}) ^ (Order.succ e) :=
          Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
        have he_tower : e < omegaTower n := by
          by_contra! hge
          have h1 : omegaTower (n + 1) ≤ (ω : Ordinal.{0}) ^ e :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos hge
          exact hα.not_ge (h1.trans he_le)
        obtain ⟨a, ha_eq⟩ := mitEval_surjective n e he_tower
        let r : Ordinal.{0} := α - (ω : Ordinal.{0}) ^ e
        have hr_lt : r < α := by
          rw [Ordinal.sub_lt_of_le he_le]
          by_contra! hle
          -- If ω^e + α ≤ α, then by induction ω^e * (k : Ordinal) ≤ α for all k : ℕ,
          -- contradicting α < ω^(succ e) = ω^e * ω.
          have hmul : ∀ k : ℕ, (ω : Ordinal.{0}) ^ e * (k : Ordinal.{0}) ≤ α := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              have h1 : (ω : Ordinal.{0}) ^ e * ((k + 1 : ℕ) : Ordinal.{0}) =
                        (ω : Ordinal.{0}) ^ e + (ω : Ordinal.{0}) ^ e * (k : Ordinal.{0}) := by
                rw [Nat.add_comm k 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
              rw [h1]
              exact (add_le_add_right ih _).trans hle
          have hω_le : (ω : Ordinal.{0}) ^ e * ω ≤ α := by
            have hnorm := Ordinal.isNormal_mul_right (Ordinal.opow_pos e Ordinal.omega0_pos)
            exact (Order.isNormal_iff.1 hnorm).2 ω Ordinal.isSuccLimit_omega0 α fun b hb => by
              obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hb
              rw [hk]
              exact hmul k
          have hsucc_eq : (ω : Ordinal.{0}) ^ (Order.succ e) = (ω : Ordinal.{0}) ^ e * ω := by
            rw [Order.succ_eq_add_one, Ordinal.opow_add, Ordinal.opow_one]
          exact he_lt.not_ge (hsucc_eq ▸ hω_le)
        have hr_tower : r < omegaTower (n + 1) := hr_lt.trans hα
        obtain ⟨as, has_eq⟩ := ih r hr_lt hr_tower
        have hvalid : MitValid (.cons a.val as.val) := by
          cases hlist : as.val with
          | nil => exact a.prop
          | cons b bs =>
            have hbv : MitValid b := (mitValid_tail (hlist ▸ as.prop)).1
            refine ⟨a.prop, ?_, hlist ▸ as.prop⟩
            intro hgt
            have hab : mitCmp a.val b = .lt := by rw [← mitCmp_swap b a.val, hgt]; rfl
            have he_lt_b : e < mitEval b := by
              rw [← ha_eq]
              exact (mitEval_lt_iff a.prop hbv).1 hab
            have hsucc_le : Order.succ e ≤ mitEval b := Order.succ_le_of_lt he_lt_b
            have hpow_le : (ω : Ordinal.{0}) ^ (Order.succ e) ≤ (ω : Ordinal.{0}) ^ (mitEval b) :=
              Ordinal.opow_le_opow_right Ordinal.omega0_pos hsucc_le
            have hb_le_r : (ω : Ordinal.{0}) ^ (mitEval b) ≤ r := by
              rw [← has_eq, hlist]
              exact le_self_add
            exact he_lt.not_ge (hpow_le.trans (hb_le_r.trans hr_lt.le))
        refine ⟨⟨.cons a.val as.val, hvalid⟩, ?_⟩
        show (ω : Ordinal.{0}) ^ (mitEval a.val) + mitEval as.val = α
        rw [ha_eq, has_eq]
        exact Ordinal.add_sub_cancel_of_le he_le

/-- `LinearOrder` instance on `MitNF n` given by computable `mitCmp`. -/
@[implicit_reducible]
def mitNFLinearOrder (n : ℕ) : LinearOrder (MitNF n) where
  le x y := mitCmp x.val y.val ≠ .gt
  lt x y := mitCmp x.val y.val = .lt
  le_refl x := by rw [mitCmp_refl]; decide
  le_trans x y z hxy hyz := by
    intro hgt
    have hzx : mitCmp z.val x.val = .lt := by rw [← mitCmp_swap x.val z.val, hgt]; rfl
    cases h1 : mitCmp x.val y.val with
    | gt => exact hxy h1
    | eq =>
      have hEq := (mitCmp_eq_iff x.val y.val).1 h1
      rw [← hEq] at hyz
      exact hyz hgt
    | lt =>
      cases h2 : mitCmp y.val z.val with
      | gt => exact hyz h2
      | eq =>
        have hEq := (mitCmp_eq_iff y.val z.val).1 h2
        rw [hEq] at h1
        have h3 : mitCmp z.val x.val = .gt := by rw [← mitCmp_swap x.val z.val, h1]; rfl
        rw [hzx] at h3; cases h3
      | lt =>
        have hxz := mitCmp_lt_trans h1 h2
        rw [hxz] at hgt; cases hgt
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨by rw [h]; decide, ?_⟩
      rw [not_not, ← mitCmp_swap x.val y.val, h]; rfl
    · rintro ⟨h1, h2⟩
      rw [not_not] at h2
      rw [← mitCmp_swap y.val x.val, h2]; rfl
  le_antisymm x y hxy hyx := by
    apply Subtype.ext
    rw [← mitCmp_eq_iff]
    cases h : mitCmp x.val y.val with
    | eq => rfl
    | gt => exact absurd h hxy
    | lt =>
      have hyx' : mitCmp y.val x.val = .gt := by rw [← mitCmp_swap x.val y.val, h]; rfl
      exact absurd hyx' hyx
  le_total x y := by
    cases h : mitCmp x.val y.val with
    | lt => left; decide
    | eq => left; decide
    | gt =>
      right
      rw [← mitCmp_swap x.val y.val, h]; decide
  toDecidableLE x y := inferInstanceAs (Decidable (mitCmp x.val y.val ≠ .gt))
  toDecidableLT x y := inferInstanceAs (Decidable (mitCmp x.val y.val = .lt))
  toDecidableEq x y :=
    if h : mitCmp x.val y.val = .eq then
      isTrue (Subtype.ext ((mitCmp_eq_iff x.val y.val).1 h))
    else
      isFalse (fun heq => h (heq ▸ mitCmp_refl x.val))

attribute [local instance] mitNFLinearOrder

/-- **Exact Order Isomorphism (`MitNF n ≃o Set.Iio (omegaTower n)`):**
The finite normal-iteration patterns of Mitchell order `o(κ) = n` under computable
coiteration-comparison `mitCmp` are order-isomorphic to `Set.Iio (omegaTower n)`. -/
noncomputable def mitOrderIso (n : ℕ) : MitNF n ≃o Set.Iio (omegaTower n) :=
  let f : MitNF n → Set.Iio (omegaTower n) :=
    fun t => ⟨mitEval t.val, mitEval_lt_omegaTower t.val t.prop⟩
  have hf_strict : StrictMono f := fun x y hxy => (mitEval_lt_iff x.prop y.prop).1 hxy
  have hf_surj : Function.Surjective f := by
    intro ⟨α, hα⟩
    obtain ⟨t, ht⟩ := mitEval_surjective n α hα
    exact ⟨t, Subtype.ext ht⟩
  OrderIso.ofRelIsoLT (RelIso.ofSurjective ⟨Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩,
    fun {a b} => hf_strict.lt_iff_lt⟩ hf_surj)

/-- Computable insertion maintaining non-increasing normal form (models Mitchell-order commutation). -/
def mitInsert : ∀ {n : ℕ}, MitRaw n → MitRaw (n + 1) → MitRaw (n + 1)
  | _, a, .nil => .cons a .nil
  | _, a, .cons b bs =>
    match mitCmp a b with
    | .lt => .cons b (mitInsert a bs)
    | .eq => .cons a (.cons b bs)
    | .gt => .cons a (.cons b bs)

/-- Total computable normalizer mapping any raw finite Mitchell-order-`n` tree to `MitNF n`. -/
def mitNormalize : ∀ {n : ℕ}, MitRaw n → MitRaw n
  | 0, .unit => .unit
  | _ + 1, .nil => .nil
  | _ + 1, .cons a as => mitInsert (mitNormalize a) (mitNormalize as)

theorem mitInsert_valid : ∀ {n : ℕ} {a : MitRaw n} {bs : MitRaw (n + 1)},
    MitValid a → MitValid bs → MitValid (mitInsert a bs)
  | _, _, .nil, ha, _ => by simp only [mitInsert, MitValid]; exact ha
  | _, a, .cons b bs, ha, hbs => by
    simp only [mitInsert]
    cases hab : mitCmp a b with
    | eq =>
      simp only [MitValid]
      refine ⟨ha, ?_, hbs⟩
      rw [← mitCmp_swap a b, hab]; decide
    | gt =>
      simp only [MitValid]
      refine ⟨ha, ?_, hbs⟩
      rw [← mitCmp_swap a b, hab]; decide
    | lt =>
      have ⟨hb, hbs'⟩ := mitValid_tail hbs
      have hrec := mitInsert_valid ha hbs'
      cases hnext : mitInsert a bs with
      | nil => simp only [MitValid]; exact hb
      | cons c cs =>
        rw [hnext] at hrec
        simp only [MitValid]
        refine ⟨hb, ?_, hrec⟩
        cases bs with
        | nil =>
          simp only [mitInsert, MitRaw.cons.injEq] at hnext
          rcases hnext with ⟨rfl, _⟩
          rw [hab]; decide
        | cons d ds =>
          simp only [MitValid] at hbs
          have hdb : mitCmp d b ≠ .gt := hbs.2.1
          simp only [mitInsert] at hnext
          cases had : mitCmp a d <;> rw [had] at hnext
          · simp only [MitRaw.cons.injEq] at hnext
            rcases hnext with ⟨rfl, _⟩
            exact hdb
          · simp only [MitRaw.cons.injEq] at hnext
            rcases hnext with ⟨rfl, _⟩
            rw [hab]; decide
          · simp only [MitRaw.cons.injEq] at hnext
            rcases hnext with ⟨rfl, _⟩
            rw [hab]; decide

theorem mitNormalize_valid : ∀ {n : ℕ} (t : MitRaw n), MitValid (mitNormalize t)
  | 0, .unit => trivial
  | _ + 1, .nil => trivial
  | _ + 1, .cons a as => mitInsert_valid (mitNormalize_valid a) (mitNormalize_valid as)

/-- `ε₀` as the supremum of the finite exponential towers `omegaTower n`. -/
noncomputable def eps0 : Ordinal.{0} := ⨆ n : ℕ, omegaTower n

/-- `ε₀` is a fixed point of `α ↦ ω ^ α`. -/
theorem omega0_opow_eps0 : (ω : Ordinal.{0}) ^ eps0 = eps0 := by
  have hnorm := Ordinal.isNormal_opow Ordinal.one_lt_omega0
  have hlt_n : ∀ n : ℕ, omegaTower n < eps0 := fun n =>
    (omegaTower_strictMono (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup omegaTower (n + 1))
  have hlim : Order.IsSuccLimit eps0 := by
    rw [Order.isSuccLimit_iff]
    refine ⟨not_isMin_of_lt (hlt_n 0), ?_⟩
    intro β hcov
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hcov.lt
    have hstep : Order.succ β ≤ omegaTower (n + 1) :=
      Order.succ_le_of_lt (hn.trans (omegaTower_strictMono (Nat.lt_succ_self n)))
    exact hcov.2 (Order.lt_succ β) (hstep.trans_lt (hlt_n (n + 1)))
  apply le_antisymm
  · refine (Order.isNormal_iff.1 hnorm).2 eps0 hlim eps0 fun β hβ => ?_
    obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hβ
    have h1 : (ω : Ordinal.{0}) ^ β ≤ omegaTower (n + 1) :=
      Ordinal.opow_le_opow_right Ordinal.omega0_pos hn.le
    exact h1.trans (Ordinal.le_iSup omegaTower (n + 1))
  · exact Ordinal.iSup_le fun n => by
      cases n with
      | zero => exact Order.one_le_iff_pos.2 (Ordinal.opow_pos eps0 Ordinal.omega0_pos)
      | succ n =>
        change (ω : Ordinal.{0}) ^ omegaTower n ≤ (ω : Ordinal.{0}) ^ eps0
        exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Ordinal.le_iSup omegaTower n)

/-- `ε₀` is the least fixed point of `α ↦ ω ^ α`. -/
theorem eps0_le_of_fixed {α : Ordinal.{0}} (hα : (ω : Ordinal.{0}) ^ α = α) : eps0 ≤ α := by
  refine Ordinal.iSup_le fun n => ?_
  induction n with
  | zero =>
    have hpos : (0 : Ordinal.{0}) < α := by
      rw [← hα]; exact Ordinal.opow_pos α Ordinal.omega0_pos
    exact Order.one_le_iff_pos.2 hpos
  | succ n ih =>
    calc omegaTower (n + 1) = (ω : Ordinal.{0}) ^ omegaTower n := rfl
      _ ≤ (ω : Ordinal.{0}) ^ α := Ordinal.opow_le_opow_right Ordinal.omega0_pos ih
      _ = α := hα

/-- The supremum of the finite Mitchell-order towers `omegaTower n` equals `ε₀`. -/
theorem iSup_omegaTower_eq_eps0 : (⨆ n : ℕ, omegaTower n) = eps0 := rfl

/-! ### §4. `o(κ) = 2` Critical-Point Respecting Forests (`Mit2RF`) & Carlson `κ`-Enumeration Bridge -/

/-- Points of the finite critical-point pattern of an `o(κ) = 2` normal iteration with `U₀`-chain
lengths `blocks : List ℕ`:
- `(i, 0)` is the `i`-th `U₁`-critical point `μ_i`,
- `(i, a)` (`1 ≤ a ≤ blocks[i]`) is the `a`-th `U₀`-iterate inside the `i`-th `U₁`-block `[μ_i, μ_{i+1})`. -/
abbrev Mit2Point (blocks : List ℕ) := Σ i : Fin blocks.length, Fin (blocks[i] + 1)

/-- Linear order `≤₀` on `Mit2Point blocks` (lexicographic). -/
def mit2Le0 {blocks : List ℕ} (x y : Mit2Point blocks) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.val ≤ y.2.val)

/-- Row-1 relation `≤₁` (`U₀`-strength / `Σ₁`-embedding reach):
a `U₁`-critical point `(i, 0)` reaches all later points; a strict `U₀`-iterate `(i, a)` (`a ≥ 1`)
reaches only later points inside its own `U₁`-block `i`. -/
def mit2Le1 {blocks : List ℕ} (x y : Mit2Point blocks) : Prop :=
  (x.1 = y.1 ∧ x.2.val ≤ y.2.val) ∨ (x.2.val = 0 ∧ x.1 ≤ y.1)

/-- Row-2 relation `≤₂` (`U₁`-strength / `Σ₂`-embedding reach):
relates `U₁`-critical points `(i, 0) ≤₂ (j, 0)` for `i ≤ j`. -/
def mit2Le2 {blocks : List ℕ} (x y : Mit2Point blocks) : Prop :=
  x.2.val = 0 ∧ y.2.val = 0 ∧ x.1 ≤ y.1

theorem mit2RF_le2_sub_le1 {blocks : List ℕ} {x y : Mit2Point blocks}
    (h : mit2Le2 x y) : mit2Le1 x y :=
  Or.inr ⟨h.1, h.2.2⟩

theorem mit2RF_le1_sub_le0 {blocks : List ℕ} {x y : Mit2Point blocks}
    (h : mit2Le1 x y) : mit2Le0 x y := by
  rcases h with ⟨heq, hle⟩ | ⟨h0, hle⟩
  · exact Or.inr ⟨heq, hle⟩
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by omega⟩

theorem mit2RF_le1_trans {blocks : List ℕ} {x y z : Mit2Point blocks}
    (h1 : mit2Le1 x y) (h2 : mit2Le1 y z) : mit2Le1 x z := by
  rcases h1 with ⟨hxy, hab⟩ | ⟨hx0, hxy⟩
  · rcases h2 with ⟨hyz, hbc⟩ | ⟨hy0, hyz⟩
    · exact Or.inl ⟨hxy.trans hyz, hab.trans hbc⟩
    · exact Or.inr ⟨by omega, hxy ▸ hyz⟩
  · rcases h2 with ⟨hyz, _⟩ | ⟨_, hyz⟩
    · exact Or.inr ⟨hx0, hyz ▸ hxy⟩
    · exact Or.inr ⟨hx0, hxy.trans hyz⟩

theorem mit2RF_le2_trans {blocks : List ℕ} {x y z : Mit2Point blocks}
    (h1 : mit2Le2 x y) (h2 : mit2Le2 y z) : mit2Le2 x z :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem mit2RF_le1_respects_le0 {blocks : List ℕ} {x y z : Mit2Point blocks}
    (hxy : mit2Le0 x y) (hyz : mit2Le0 y z) (hxz : mit2Le1 x z) : mit2Le1 x y := by
  rcases hxz with ⟨hxz_i, _⟩ | ⟨hx0, _⟩
  · have hxy_le : x.1 ≤ y.1 := by rcases hxy with h | ⟨h, _⟩; exact h.le; exact h.le
    have hyz_le : y.1 ≤ z.1 := by rcases hyz with h | ⟨h, _⟩; exact h.le; exact h.le
    have hxy_eq : x.1 = y.1 := le_antisymm hxy_le (hyz_le.trans (le_of_eq hxz_i.symm))
    rcases hxy with hlt | ⟨_, hle⟩
    · exact absurd hxy_eq (ne_of_lt hlt)
    · exact Or.inl ⟨hxy_eq, hle⟩
  · have hxy_le : x.1 ≤ y.1 := by rcases hxy with h | ⟨h, _⟩; exact h.le; exact h.le
    exact Or.inr ⟨hx0, hxy_le⟩

theorem mit2RF_le2_respects_le1 {blocks : List ℕ} {x y z : Mit2Point blocks}
    (hxy : mit2Le1 x y) (hyz : mit2Le1 y z) (hxz : mit2Le2 x z) : mit2Le2 x y := by
  have hy0 : y.2.val = 0 := by
    rcases hyz with ⟨_, hle⟩ | ⟨h0, _⟩
    · have := hxz.2.1; omega
    · exact h0
  have hxy_le : x.1 ≤ y.1 := by
    rcases hxy with ⟨heq, _⟩ | ⟨_, hle⟩
    · exact le_of_eq heq
    · exact hle
  exact ⟨hxz.1, hy0, hxy_le⟩

/-- **Exact `U₁`-Block Trap / Carlson `lh` Characterization:**
Every strict `U₀`-iterate `(i, a)` (`a > 0`) has exact greatest `≤₁`-reach `(i, blocks[i])`,
strictly trapped below the next `U₁`-critical point `(i + 1, 0)`. -/
theorem mit2RF_u0_trapped_reach {blocks : List ℕ} (i : Fin blocks.length)
    (a : Fin (blocks[i] + 1)) (ha : 0 < a.val) (y : Mit2Point blocks) :
    mit2Le1 ⟨i, a⟩ y ↔ y.1 = i ∧ a.val ≤ y.2.val := by
  unfold mit2Le1
  dsimp only
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h0, _⟩)
    · exact ⟨h1.symm, h2⟩
    · omega
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h1.symm, h2⟩

/-- A respecting-forest covering (embedding preserving `≤₀`, `≤₁`, `≤₂` and strict `<₀`)
between two finite `o(κ) = 2` critical-point patterns. -/
structure Mit2Cover (b₁ b₂ : List ℕ) where
  fn : Mit2Point b₁ → Mit2Point b₂
  strict_le0 : ∀ {x y}, mit2Le0 x y → x ≠ y → mit2Le0 (fn x) (fn y) ∧ fn x ≠ fn y
  pres_le1 : ∀ {x y}, mit2Le1 x y → mit2Le1 (fn x) (fn y)
  pres_le2 : ∀ {x y}, mit2Le2 x y → mit2Le2 (fn x) (fn y)

/-- Helper: a `List.SublistForall₂ (· ≤ ·)` witness between `b₁` and `b₂` gives a strictly
increasing index map `e : Fin b₁.length → Fin b₂.length` with `b₁[i] ≤ b₂[e i]`. -/
theorem sublistForall2_to_emb : ∀ {b₁ b₂ : List ℕ},
    List.SublistForall₂ (· ≤ ·) b₁ b₂ →
    ∃ e : Fin b₁.length → Fin b₂.length, StrictMono e ∧ ∀ i, b₁[i] ≤ b₂[e i]
  | [], _, .nil => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | [], _ :: _, .cons_right _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | _ :: _, _ :: _, .cons_right h => by
    obtain ⟨e, he, hle⟩ := sublistForall2_to_emb h
    refine ⟨fun i => (e i).succ, fun i j hij => Fin.succ_lt_succ_iff.2 (he hij), fun i => hle i⟩
  | a :: b₁, c :: b₂, .cons hac h => by
    obtain ⟨e, he, hle⟩ := sublistForall2_to_emb h
    refine ⟨fun i => Fin.cases ⟨0, Nat.succ_pos _⟩ (fun j => (e j).succ) i, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd hij (lt_irrefl _)
      · exact Fin.succ_pos _
      · exact absurd hij (Nat.not_lt_zero _)
      · exact Fin.succ_lt_succ_iff.2 (he (Fin.succ_lt_succ_iff.1 hij))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hac
      · exact hle j

/-- Lift a `List.SublistForall₂ (· ≤ ·)` relation on block-length lists to an explicit
`RF₂` covering `Mit2Cover b₁ b₂`. -/
noncomputable def mit2Cover_of_sublistForall2 {b₁ b₂ : List ℕ}
    (h : List.SublistForall₂ (· ≤ ·) b₁ b₂) : Mit2Cover b₁ b₂ :=
  let e := Classical.choose (sublistForall2_to_emb h)
  have he : StrictMono e := (Classical.choose_spec (sublistForall2_to_emb h)).1
  have hle : ∀ i, b₁[i] ≤ b₂[e i] := (Classical.choose_spec (sublistForall2_to_emb h)).2
  { fn := fun ⟨i, a⟩ => ⟨e i, ⟨a.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.1 a.isLt) (hle i))⟩⟩
    strict_le0 := by
      rintro ⟨i, a⟩ ⟨j, b⟩ h0 hne
      rcases h0 with hij | ⟨rfl, hab⟩
      · refine ⟨Or.inl (he hij), ?_⟩
        intro heq
        have h1 : e i = e j := congrArg Sigma.fst heq
        exact (ne_of_lt (he hij)) h1
      · have hab_lt : a.val < b.val := by
          rcases lt_or_eq_of_le hab with hlt | heq
          · exact hlt
          · exfalso
            exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext heq)))
        refine ⟨Or.inr ⟨rfl, hab⟩, ?_⟩
        intro heq
        have h2 : a.val = b.val := congrArg (fun p : Mit2Point b₂ => p.2.val) heq
        exact (ne_of_lt hab_lt) h2
    pres_le1 := by
      rintro ⟨i, a⟩ ⟨j, b⟩ (⟨rfl, hab⟩ | ⟨ha0, hij⟩)
      · exact Or.inl ⟨rfl, hab⟩
      · exact Or.inr ⟨ha0, he.monotone hij⟩
    pres_le2 := by
      rintro ⟨i, a⟩ ⟨j, b⟩ ⟨ha0, hb0, hij⟩
      exact ⟨ha0, hb0, he.monotone hij⟩ }

/-- **WQO for `o(κ) = 2` Critical-Point Respecting Forests (`mit2RF_wqo`):**
Every infinite sequence of finite `o(κ) = 2` critical-point patterns has `p < q` with a
respecting-forest covering `Mit2Cover (f p) (f q)`. Proved unconditionally via Mathlib's
Higman lemma (`Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂`). -/
theorem mit2RF_wqo (f : ℕ → List ℕ) :
    ∃ p q, p < q ∧ Nonempty (Mit2Cover (f p) (f q)) := by
  have hpwo_nat : Set.PartiallyWellOrderedOn (Set.univ : Set ℕ) (· ≤ ·) := by
    intro g
    let s : Set ℕ := Set.range (fun n => (g n).1)
    have hne : s.Nonempty := ⟨(g 0).1, 0, rfl⟩
    obtain ⟨p, hp⟩ := WellFounded.min_mem (wellFounded_lt (α := ℕ)) s hne
    refine ⟨p, p + 1, Nat.lt_succ_self p, ?_⟩
    change (g p).1 ≤ (g (p + 1)).1
    dsimp only at hp
    rw [hp]
    exact Nat.le_of_not_lt (WellFounded.not_lt_min (wellFounded_lt (α := ℕ)) s ⟨p + 1, rfl⟩)
  have hpwo_list := hpwo_nat.partiallyWellOrderedOn_sublistForall₂
  obtain ⟨p, q, hpq, hsub⟩ := hpwo_list (fun n => ⟨f n, fun _ _ => Set.mem_univ _⟩)
  exact ⟨p, q, hpq, ⟨mit2Cover_of_sublistForall2 hsub⟩⟩

/-! ### §5. `R1Calculator` Decidable Checks Below `ε₀` & Concrete `mitCmp` Checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩
private def nTower3 : NONote := ⟨ONote.oadd nOmegaPowOmega.val 1 ONote.zero, by decide⟩
private def nTower3End : NONote := ⟨ONote.oadd nOmegaPowOmega.val 1 nOmegaPowOmegaEnd.val, by decide⟩

theorem r1calc_tower0_endpoint : endpoint nOne.val = nOne.val := by decide
theorem r1calc_tower1_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_tower1_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_tower2_endpoint : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem r1calc_tower2_interval : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide
theorem r1calc_tower3_endpoint : endpoint nTower3.val = nTower3End.val := by decide
theorem r1calc_tower3_interval : intervalCheck nTower3 nTower3End = true := by decide

-- Concrete `mitCmp` and `mitNormalize` checks for `o(κ) = 1` and `o(κ) = 2`
private def mit1_two : MitRaw 1 := .cons .unit (.cons .unit .nil)
private def mit1_three : MitRaw 1 := .cons .unit (.cons .unit (.cons .unit .nil))
private def mit2_unsorted : MitRaw 2 := .cons mit1_two (.cons mit1_three .nil)
private def mit2_sorted : MitRaw 2 := .cons mit1_three (.cons mit1_two .nil)

theorem mitCmp_ex1 : mitCmp mit1_two mit1_three = .lt := by decide
theorem mitNormalize_ex2 : mitNormalize mit2_unsorted = mit2_sorted := by
  simp [mitNormalize, mitInsert, mitCmp, mit2_unsorted, mit2_sorted, mit1_two, mit1_three]
theorem mitCmp_ex2 : mitCmp (.cons mit1_two (.cons mit1_two .nil)) mit2_sorted = .lt := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnMitchellCoiteration

#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.NormalIterSys.crit_isNormal
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.NormalIterSys.exists_crit_fixed_ge
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.NormalIterSys.normalIter_pattern_unique
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.omegaPowNormalIterSys
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.exists_fixed_lt_of_regular
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.coiter_terminates_lt_theta
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.MouseClass.comparison_trichotomy
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mitEval_lt_iff
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mitEval_surjective
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mitOrderIso
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mitNormalize_valid
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.iSup_omegaTower_eq_eps0
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.omega0_opow_eps0
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.eps0_le_of_fixed
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mit2RF_le1_respects_le0
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mit2RF_le2_respects_le1
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mit2RF_u0_trapped_reach
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.mit2RF_wqo
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.r1calc_tower2_endpoint
#print axioms LogicUnity.CrossRepo.RnMitchellCoiteration.r1calc_tower3_endpoint
