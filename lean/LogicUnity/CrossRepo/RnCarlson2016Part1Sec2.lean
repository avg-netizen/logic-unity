import Mathlib.SetTheory.Ordinal.Arithmetic
import R1Calculator.Correctness

/-!
# Carlson (2016) *Structural Properties of `R₂`, Part I* (§2, Variants of `R₂`)

Formalizes unconditionally for every additively indecomposable ordinal `ρ > 0`
Section 2 of Timothy J. Carlson, *Structural Properties of `R₂`, Part I*
(`arXiv:1603.02106`):

1. **Definition 2.1 (`fOp`, `AddIndec`)**: The unary operations `f_ξ^ρ` (`ξ < ρ`)
   on `Ordinal.{u}` and additive indecomposability of `ρ`.
2. **Definition 2.3 (`rem`)**: The remainder `rem_ρ(α) = α % ρ` and its uniqueness.
3. **Lemma 2.2 (`lemma_2_2_1`–`lemma_2_2_8`)**: Indecomposable ordinals of `R_ρ`,
   closed sets (unions, intersections, initial segments, `Iio α`, `Ici α`,
   `X ∩ Ici α`).
4. **Lemma 2.4 (`lemma_2_4_1_imp_2`, `lemma_2_4_2_imp_3`, `lemma_2_4_3_imp_1`,
   `lemma_2_4_tfae`)**: Equivalent characterizations of `R_ρ`-embeddings on a
   `ρ`-closed set `X`, using the **corrected** clause `(2)` (`σ + ξ ∈ X` instead
   of the printed typo `σ + ρ ∈ X`), plus a Lean counterexample
   (`lemma_2_4_typo_counterexample`) showing the literal printed condition fails.
5. **Lemma 2.5 (`lemma_2_5`)**: Unique extension of an order-preserving map on the
   `ρ`-divisible elements of a `ρ`-closed set `X` to an `R_ρ`-embedding of `X`.
6. **Lemma 2.6 (`lemma_2_6_1`, `lemma_2_6_2`)**: Final-segment isomorphisms
   `[ρ · α, ∞) ≅ Ord` and `[α + ξ, ∞) ≅ [1, ∞)` for `0 < ξ < ρ`.
7. **Lemma 2.7 (`lemma_2_7`)**: The least ordinal moved by an `R_ρ`-embedding of a
   `ρ`-closed set `X` is divisible by `ρ`.
8. **Definition 2.8 & Lemma 2.9 (`IsRhoCovering`, `IsRhoCoveringSet`,
   `lemma_2_9_1`, `lemma_2_9_2`, `lemma_2_9_3`)**: `ρ`-coverings, composition,
   transitivity, and closedness of the range.
9. **`R1Calculator` `< ε₀` corroborations** (`endpoint`, `intervalCheck`, `by decide`)
   for the `ρ = 1` (pure `R₂`) specialization.
-/

namespace LogicUnity.CrossRepo.RnCarlson2016Part1Sec2

universe u

open Ordinal

/-! ### Small Ordinal Arithmetic Helpers -/

private lemma ord_add_lt_add_left {a b c : Ordinal.{u}} (h : b < c) : a + b < a + c :=
  (add_lt_add_iff_left a).mpr h

private lemma ord_add_le_add_left {a b c : Ordinal.{u}} (h : b ≤ c) : a + b ≤ a + c :=
  (add_le_add_iff_left a).mpr h

private lemma ord_lt_add_of_pos_right {a b : Ordinal.{u}} (h : 0 < b) : a < a + b := by
  simpa using ord_add_lt_add_left (a := a) h

private lemma ord_mul_lt_mul_iff_left {a b c : Ordinal.{u}} (ha : 0 < a) :
    a * b < a * c ↔ b < c := by
  constructor
  · intro h
    by_contra hge
    push Not at hge
    exact not_le_of_gt h (mul_le_mul_right hge a)
  · intro h
    exact (mul_lt_mul_iff_right₀ ha).mpr h

private lemma ord_mul_left_inj {a b c : Ordinal.{u}} (ha : 0 < a) :
    a * b = a * c ↔ b = c := by
  constructor
  · intro h
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · exact absurd h (ne_of_lt ((ord_mul_lt_mul_iff_left ha).mpr hlt))
    · rfl
    · exact absurd h.symm (ne_of_lt ((ord_mul_lt_mul_iff_left ha).mpr hgt))
  · intro h; rw [h]

private lemma ord_sub_eq_of_eq_add {a b c : Ordinal.{u}} (h : a = b + c) : a - b = c := by
  rw [h, Ordinal.add_sub_cancel]

private lemma ord_add_left_cancel {a b c : Ordinal.{u}} (h : a + b = a + c) : b = c := by
  calc b = (a + b) - a := (Ordinal.add_sub_cancel a b).symm
    _ = (a + c) - a := by rw [h]
    _ = c := Ordinal.add_sub_cancel a c

private lemma ord_mul_add_div {ρ δ ε : Ordinal.{u}} (hρ : 0 < ρ) (hε : ε < ρ) :
    (ρ * δ + ε) / ρ = δ := by
  have hρne : ρ ≠ 0 := ne_of_gt hρ
  rw [Ordinal.mul_add_div δ hρne, Ordinal.div_eq_zero_of_lt hε, add_zero]

private lemma ord_mul_add_mod {ρ δ ε : Ordinal.{u}} (hε : ε < ρ) :
    (ρ * δ + ε) % ρ = ε := by
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hε
  have hd : (ρ * δ + ε) / ρ = δ := ord_mul_add_div hρ hε
  have h1 := Ordinal.div_add_mod (ρ * δ + ε) ρ
  rw [hd] at h1
  exact ord_add_left_cancel h1

/-! ### Additive indecomposability and Definitions 2.1, 2.3 -/

/-- An ordinal `ρ` is additively indecomposable (and positive): `0 < ρ` and closed under `+`. -/
def AddIndec (ρ : Ordinal.{u}) : Prop :=
  0 < ρ ∧ ∀ α β, α < ρ → β < ρ → α + β < ρ

lemma AddIndec.pos {ρ : Ordinal.{u}} (hρ : AddIndec ρ) : 0 < ρ := hρ.1

lemma AddIndec.ne_zero {ρ : Ordinal.{u}} (hρ : AddIndec ρ) : ρ ≠ 0 :=
  ne_of_gt hρ.1

/-- Left absorption: if `ρ` is additively indecomposable and `α < ρ`, then `α + ρ = ρ`. -/
lemma AddIndec.add_eq_self {ρ α : Ordinal.{u}} (hρ : AddIndec ρ) (hα : α < ρ) :
    α + ρ = ρ := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hsub : ρ - α < ρ := by
      have h1 : α + (ρ - α) = ρ := Ordinal.add_sub_cancel_of_le (le_of_lt hα)
      by_contra hge
      push Not at hge
      have h2 : α + ρ ≤ α + (ρ - α) := ord_add_le_add_left hge
      rw [h1] at h2
      exact not_le_of_gt hgt h2
    have h2 : α + (ρ - α) = ρ := Ordinal.add_sub_cancel_of_le (le_of_lt hα)
    exact (ne_of_lt (hρ.2 α (ρ - α) hα hsub)) h2
  · exact le_add_self

/-- If `AddIndec ρ` and `0 < ξ < ρ`, then `1 < ρ` (so `ρ` is at least `ω`). -/
lemma AddIndec.one_lt_of_pos_lt {ρ ξ : Ordinal.{u}}
    (hξ0 : 0 < ξ) (hξ : ξ < ρ) : 1 < ρ :=
  lt_of_le_of_lt (Order.one_le_iff_pos.mpr hξ0) hξ

/-- Definition 2.3: the remainder `rem_ρ(α) := α % ρ`. -/
noncomputable def rem (ρ α : Ordinal.{u}) : Ordinal.{u} := α % ρ

lemma rem_lt {ρ : Ordinal.{u}} (hρ : 0 < ρ) (α : Ordinal.{u}) : rem ρ α < ρ :=
  Ordinal.mod_lt α (ne_of_gt hρ)

lemma div_add_rem (ρ α : Ordinal.{u}) : ρ * (α / ρ) + rem ρ α = α :=
  Ordinal.div_add_mod α ρ

lemma rem_eq_zero_iff_dvd {ρ α : Ordinal.{u}} (hρ : 0 < ρ) : rem ρ α = 0 ↔ ρ ∣ α := by
  constructor
  · intro h
    refine ⟨α / ρ, ?_⟩
    have := div_add_rem ρ α
    rw [h, add_zero] at this
    exact this.symm
  · rintro ⟨δ, rfl⟩
    have h := ord_mul_add_mod (ρ := ρ) (δ := δ) (ε := 0) hρ
    simp [rem] at h ⊢

/-- Uniqueness of division with remainder: if `α = ρ * δ + ε` with `ε < ρ`, then
`δ = α / ρ` and `ε = rem ρ α`. -/
lemma div_rem_unique {ρ α δ ε : Ordinal.{u}} (hε : ε < ρ) (h : α = ρ * δ + ε) :
    δ = α / ρ ∧ ε = rem ρ α := by
  have hρ : 0 < ρ := lt_of_le_of_lt zero_le hε
  subst h
  exact ⟨(ord_mul_add_div hρ hε).symm, (ord_mul_add_mod hε).symm⟩

/-- Definition 2.3 uniqueness statement: `rem ρ α` is the unique `ε < ρ` with
`∃ δ, α = ρ * δ + ε`. -/
theorem def_2_3_unique {ρ α ε : Ordinal.{u}} (hρ : 0 < ρ) :
    (ε < ρ ∧ ∃ δ, α = ρ * δ + ε) ↔ ε = rem ρ α := by
  constructor
  · rintro ⟨hε, δ, hδ⟩
    exact (div_rem_unique hε hδ).2
  · rintro rfl
    exact ⟨rem_lt hρ α, α / ρ, (div_add_rem ρ α).symm⟩

/-- Definition 2.1: the unary function `f_ξ^ρ : Ord → Ord` for `ξ < ρ`. -/
noncomputable def fOp (ρ ξ α : Ordinal.{u}) : Ordinal.{u} :=
  if rem ρ α = 0 then α + ξ else ρ * (α / ρ)

/-- Equation (1) of Definition 2.1: `f_ξ^ρ(ρ * ζ + ε)`. -/
theorem fOp_of_mul_add {ρ ξ ζ ε : Ordinal.{u}} (hε : ε < ρ) :
    fOp ρ ξ (ρ * ζ + ε) = if ε = 0 then ρ * ζ + ξ else ρ * ζ := by
  obtain ⟨hd, hr⟩ := div_rem_unique hε (rfl : ρ * ζ + ε = ρ * ζ + ε)
  by_cases h0 : ε = 0
  · subst h0
    rw [add_zero] at hr
    simp [fOp, hr.symm]
  · simp [fOp, hr.symm, hd.symm, h0]

theorem fOp_zero (ρ α : Ordinal.{u}) : fOp ρ 0 α = ρ * (α / ρ) := by
  by_cases h : rem ρ α = 0
  · simp [fOp, h]
    have := div_add_rem ρ α
    rw [h, add_zero] at this
    exact this.symm
  · simp [fOp, h]

theorem fOp_zero_eq_self_iff_dvd {ρ α : Ordinal.{u}} (hρ : 0 < ρ) :
    fOp ρ 0 α = α ↔ ρ ∣ α := by
  rw [fOp_zero]
  constructor
  · intro h; exact ⟨α / ρ, h.symm⟩
  · intro hd
    have hrem : rem ρ α = 0 := (rem_eq_zero_iff_dvd hρ).mpr hd
    have := div_add_rem ρ α
    rw [hrem, add_zero] at this
    exact this

theorem fOp_zero_le (ρ α : Ordinal.{u}) : fOp ρ 0 α ≤ α := by
  rw [fOp_zero]
  calc ρ * (α / ρ) ≤ ρ * (α / ρ) + rem ρ α := le_self_add
    _ = α := div_add_rem ρ α

/-! ### Indecomposable ordinals and closed sets (Lemma 2.2) -/

/-- An ordinal `α` is indecomposable in `R_ρ` iff it is not of the form `f_ξ^ρ(β)`
for any `ξ < ρ` and `β < α`. -/
def IsRhoIndec (ρ α : Ordinal.{u}) : Prop :=
  ¬ ∃ ξ < ρ, ∃ β < α, fOp ρ ξ β = α

/-- A set `X` of ordinals is closed in `R_ρ` iff whenever `α ∈ X`, `ξ < ρ`, `β < α`,
and `f_ξ^ρ(β) = α`, we have `β ∈ X`. -/
def IsRhoClosed (ρ : Ordinal.{u}) (X : Set Ordinal.{u}) : Prop :=
  ∀ α ∈ X, ∀ ξ < ρ, ∀ β < α, fOp ρ ξ β = α → β ∈ X

/-- Lemma 2.2(1): The indecomposable ordinals of `R_ρ` are those divisible by `ρ`. -/
theorem lemma_2_2_1 {ρ α : Ordinal.{u}} (hρ : 0 < ρ) :
    IsRhoIndec ρ α ↔ ρ ∣ α := by
  constructor
  · intro h
    by_contra hndvd
    apply h
    have hr0 : rem ρ α ≠ 0 := mt (rem_eq_zero_iff_dvd hρ).mp hndvd
    have hrpos : 0 < rem ρ α := pos_iff_ne_zero.mpr hr0
    have hrlt : rem ρ α < ρ := rem_lt hρ α
    refine ⟨rem ρ α, hrlt, ρ * (α / ρ), ?_, ?_⟩
    · calc ρ * (α / ρ) < ρ * (α / ρ) + rem ρ α := ord_lt_add_of_pos_right hrpos
        _ = α := div_add_rem ρ α
    · have h0 : rem ρ (ρ * (α / ρ)) = 0 := (rem_eq_zero_iff_dvd hρ).mpr ⟨α / ρ, rfl⟩
      simp [fOp, h0, div_add_rem ρ α]
  · rintro ⟨ζ, rfl⟩ ⟨ξ, hξ, β, hβlt, hβeq⟩
    have hdiv_lt : β / ρ < ζ := by
      by_contra hge
      push Not at hge
      have h1 : ρ * ζ ≤ ρ * (β / ρ) := mul_le_mul_right hge ρ
      have hle : ρ * (β / ρ) ≤ β := by
        rw [← fOp_zero]
        exact fOp_zero_le ρ β
      exact not_le_of_gt hβlt (le_trans h1 hle)
    by_cases hrem : rem ρ β = 0
    · simp only [fOp, hrem, ↓reduceIte] at hβeq
      have hβ : β = ρ * (β / ρ) := by
        have := div_add_rem ρ β
        rw [hrem, add_zero] at this
        exact this.symm
      have hlt : ρ * (β / ρ) + ξ < ρ * ζ := by
        calc ρ * (β / ρ) + ξ < ρ * (β / ρ) + ρ := ord_add_lt_add_left hξ
          _ = ρ * (Order.succ (β / ρ)) := by rw [← mul_add_one, Order.succ_eq_add_one]
          _ ≤ ρ * ζ := mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) ρ
      rw [hβ] at hβeq
      exact ne_of_lt hlt hβeq
    · simp only [fOp, hrem, ↓reduceIte] at hβeq
      have hlt : ρ * (β / ρ) < ρ * ζ := (ord_mul_lt_mul_iff_left hρ).mpr hdiv_lt
      exact ne_of_lt hlt hβeq

/-- Lemma 2.2(2): `α` is indecomposable in `R_ρ` iff `f_0^ρ(α) = α`. -/
theorem lemma_2_2_2 {ρ α : Ordinal.{u}} (hρ : 0 < ρ) :
    IsRhoIndec ρ α ↔ fOp ρ 0 α = α := by
  rw [lemma_2_2_1 hρ, fOp_zero_eq_self_iff_dvd hρ]

/-- Lemma 2.2(3): `X` is closed in `R_ρ` iff whenever `ρ ∣ σ`, `ξ < ρ`, and
`σ + ξ ∈ X`, we have `σ ∈ X`. -/
theorem lemma_2_2_3 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}} (hρ : 0 < ρ) :
    IsRhoClosed ρ X ↔ ∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → σ ∈ X := by
  constructor
  · intro hX σ ξ hd hξ hmem
    by_cases hξ0 : ξ = 0
    · simpa [hξ0] using hmem
    · have hξpos : 0 < ξ := pos_iff_ne_zero.mpr hξ0
      have hlt : σ < σ + ξ := ord_lt_add_of_pos_right hξpos
      have hr : rem ρ σ = 0 := (rem_eq_zero_iff_dvd hρ).mpr hd
      exact hX (σ + ξ) hmem ξ hξ σ hlt (by simp [fOp, hr])
  · intro h α hα ξ hξ β hβlt hβeq
    by_cases hrem : rem ρ β = 0
    · simp only [fOp, hrem, ↓reduceIte] at hβeq
      have hd : ρ ∣ β := (rem_eq_zero_iff_dvd hρ).mp hrem
      exact h β ξ hd hξ (hβeq ▸ hα)
    · simp only [fOp, hrem, ↓reduceIte] at hβeq
      have hle : ρ * (β / ρ) ≤ β := by
        rw [← fOp_zero]
        exact fOp_zero_le ρ β
      exact absurd (hβeq.symm ▸ hle) (not_le_of_gt hβlt)

/-- Equivalent form of Lemma 2.2(3): `X` is closed in `R_ρ` iff `X` is closed under `f_0^ρ`. -/
theorem lemma_2_2_3_f0 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}} (hρ : 0 < ρ) :
    IsRhoClosed ρ X ↔ ∀ α ∈ X, fOp ρ 0 α ∈ X := by
  rw [lemma_2_2_3 hρ]
  constructor
  · intro h α hα
    rw [fOp_zero]
    exact h (ρ * (α / ρ)) (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) (by rwa [div_add_rem])
  · intro h σ ξ ⟨δ, hδ⟩ hξ hmem
    subst hδ
    have hf := h (ρ * δ + ξ) hmem
    rw [fOp_zero, ord_mul_add_div hρ hξ] at hf
    exact hf

/-- Lemma 2.2(4): Arbitrary unions of `ρ`-closed sets are `ρ`-closed. -/
theorem lemma_2_2_4_sUnion {ρ : Ordinal.{u}} {S : Set (Set Ordinal.{u})}
    (hS : ∀ X ∈ S, IsRhoClosed ρ X) : IsRhoClosed ρ (⋃₀ S) := by
  rintro α ⟨X, hXS, hαX⟩ ξ hξ β hβlt hβeq
  exact ⟨X, hXS, hS X hXS α hαX ξ hξ β hβlt hβeq⟩

/-- Lemma 2.2(4): Arbitrary intersections of `ρ`-closed sets are `ρ`-closed. -/
theorem lemma_2_2_4_sInter {ρ : Ordinal.{u}} {S : Set (Set Ordinal.{u})}
    (hS : ∀ X ∈ S, IsRhoClosed ρ X) : IsRhoClosed ρ (⋂₀ S) := by
  intro α hα ξ hξ β hβlt hβeq X hXS
  exact hS X hXS α (hα X hXS) ξ hξ β hβlt hβeq

/-- Lemma 2.2(4): Binary union of `ρ`-closed sets is `ρ`-closed. -/
theorem lemma_2_2_4_union {ρ : Ordinal.{u}} {X Y : Set Ordinal.{u}}
    (hX : IsRhoClosed ρ X) (hY : IsRhoClosed ρ Y) : IsRhoClosed ρ (X ∪ Y) := by
  intro α hα ξ hξ β hβlt hβeq
  rcases hα with hαX | hαY
  · exact Or.inl (hX α hαX ξ hξ β hβlt hβeq)
  · exact Or.inr (hY α hαY ξ hξ β hβlt hβeq)

/-- Lemma 2.2(4): Binary intersection of `ρ`-closed sets is `ρ`-closed. -/
theorem lemma_2_2_4_inter {ρ : Ordinal.{u}} {X Y : Set Ordinal.{u}}
    (hX : IsRhoClosed ρ X) (hY : IsRhoClosed ρ Y) : IsRhoClosed ρ (X ∩ Y) := by
  intro α hα ξ hξ β hβlt hβeq
  exact ⟨hX α hα.1 ξ hξ β hβlt hβeq, hY α hα.2 ξ hξ β hβlt hβeq⟩

/-- Lemma 2.2(5): Any downward-closed subset (initial segment) of a `ρ`-closed set is `ρ`-closed. -/
theorem lemma_2_2_5 {ρ : Ordinal.{u}} {X Y : Set Ordinal.{u}}
    (hX : IsRhoClosed ρ X) (hYX : Y ⊆ X)
    (hinit : ∀ α ∈ Y, ∀ β < α, β ∈ X → β ∈ Y) : IsRhoClosed ρ Y := by
  intro α hα ξ hξ β hβlt hβeq
  exact hinit α hα β hβlt (hX α (hYX hα) ξ hξ β hβlt hβeq)

/-- Lemma 2.2(6): Every ordinal initial segment `Iio α` is `ρ`-closed. -/
theorem lemma_2_2_6 {ρ α : Ordinal.{u}} : IsRhoClosed ρ (Set.Iio α) := by
  intro γ hγ ξ hξ β hβlt _
  exact lt_trans hβlt hγ

/-- Lemma 2.2(7): `Ici α` is `ρ`-closed iff `ρ ∣ α`. -/
theorem lemma_2_2_7 {ρ α : Ordinal.{u}} (hρ : 0 < ρ) :
    IsRhoClosed ρ (Set.Ici α) ↔ ρ ∣ α := by
  rw [lemma_2_2_3 hρ]
  constructor
  · intro h
    have hα : ρ * (α / ρ) + rem ρ α ∈ Set.Ici α := by
      simp [Set.mem_Ici, div_add_rem]
    have hle : α ≤ ρ * (α / ρ) := h (ρ * (α / ρ)) (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) hα
    have hge : ρ * (α / ρ) ≤ α := by
      rw [← fOp_zero]
      exact fOp_zero_le ρ α
    exact ⟨α / ρ, le_antisymm hle hge⟩
  · rintro ⟨δ, rfl⟩ σ ξ hd hξ hmem
    simp only [Set.mem_Ici] at hmem ⊢
    by_contra hlt
    push Not at hlt
    have hσ : σ = ρ * (σ / ρ) := by
      have := div_add_rem ρ σ
      rw [(rem_eq_zero_iff_dvd hρ).mpr hd, add_zero] at this
      exact this.symm
    have hdiv_lt : σ / ρ < δ := by
      by_contra hge
      push Not at hge
      have h1 : ρ * δ ≤ ρ * (σ / ρ) := mul_le_mul_right hge ρ
      rw [← hσ] at h1
      exact not_le_of_gt hlt h1
    have hbad : σ + ξ < ρ * δ := by
      rw [hσ]
      calc ρ * (σ / ρ) + ξ < ρ * (σ / ρ) + ρ := ord_add_lt_add_left hξ
        _ = ρ * Order.succ (σ / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
        _ ≤ ρ * δ := mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) ρ
    exact not_le_of_gt hbad hmem

/-- Lemma 2.2(8): If `X` is `ρ`-closed and `ρ ∣ α`, then `X ∩ Ici α` is `ρ`-closed. -/
theorem lemma_2_2_8 {ρ α : Ordinal.{u}} {X : Set Ordinal.{u}} (hρ : 0 < ρ)
    (hX : IsRhoClosed ρ X) (hα : ρ ∣ α) : IsRhoClosed ρ (X ∩ Set.Ici α) :=
  lemma_2_2_4_inter hX ((lemma_2_2_7 hρ).mpr hα)

/-! ### `R_ρ`-embeddings and Lemma 2.4 (with correction & counterexample) -/

/-- An order-preserving map `h` on `X` is an `R_ρ`-embedding iff it preserves and reflects
the graph of `f_ξ^ρ` on `X` for every `ξ < ρ`. -/
def IsRhoEmb (ρ : Ordinal.{u}) (X : Set Ordinal.{u}) (h : Ordinal.{u} → Ordinal.{u}) : Prop :=
  StrictMonoOn h X ∧
    ∀ α ∈ X, ∀ β ∈ X, ∀ ξ < ρ, fOp ρ ξ α = β ↔ fOp ρ ξ (h α) = h β

/-- Helper: characterization of `f_ξ^ρ(α) = β` using `rem` (used in Lemma 2.4, `3 ⇒ 1`). -/
lemma fOp_eq_iff_rem {ρ ξ α β : Ordinal.{u}} (hρ : 0 < ρ) (hξ : ξ < ρ) :
    fOp ρ ξ α = β ↔
      (rem ρ β = ξ ∧ α = ρ * (β / ρ)) ∨
      (rem ρ α ≠ 0 ∧ β = ρ * (α / ρ)) := by
  constructor
  · intro h
    by_cases hr : rem ρ α = 0
    · left
      simp only [fOp, hr, ↓reduceIte] at h
      have hα : α = ρ * (α / ρ) := by
        have := div_add_rem ρ α
        rw [hr, add_zero] at this
        exact this.symm
      rw [hα] at h
      obtain ⟨hd, hrm⟩ := div_rem_unique hξ h.symm
      exact ⟨hrm.symm, by rw [hα, hd]⟩
    · right
      simp only [fOp, hr, ↓reduceIte] at h
      exact ⟨hr, h.symm⟩
  · rintro (⟨hrm, hα⟩ | ⟨hr, hβ⟩)
    · have h0 : rem ρ α = 0 := by
        rw [hα]
        exact (rem_eq_zero_iff_dvd hρ).mpr ⟨β / ρ, rfl⟩
      simp only [fOp, h0, ↓reduceIte]
      rw [hα, ← hrm, div_add_rem]
    · simp only [fOp, hr, ↓reduceIte]
      exact hβ.symm

/-- Helper: inside a `ρ`-closed set `Z`, `γ = ρ * (ε / ρ)` is the greatest `δ ∈ Z` with
`δ ≤ ε` and `rem ρ δ = 0`. -/
lemma isGreatest_dvd_le {ρ ε γ : Ordinal.{u}} {Z : Set Ordinal.{u}} (hρ : 0 < ρ)
    (hZ : IsRhoClosed ρ Z) (hε : ε ∈ Z) (hγ : γ ∈ Z) :
    γ = ρ * (ε / ρ) ↔ (γ ≤ ε ∧ rem ρ γ = 0 ∧ ∀ δ ∈ Z, δ ≤ ε → rem ρ δ = 0 → δ ≤ γ) := by
  have hf0 : ρ * (ε / ρ) ∈ Z := by
    rw [← fOp_zero]
    exact (lemma_2_2_3_f0 hρ).mp hZ ε hε
  constructor
  · rintro rfl
    refine ⟨?_, (rem_eq_zero_iff_dvd hρ).mpr ⟨ε / ρ, rfl⟩, ?_⟩
    · rw [← fOp_zero]; exact fOp_zero_le ρ ε
    · intro δ _ hδε hd0
      have hδ : δ = ρ * (δ / ρ) := by
        have := div_add_rem ρ δ
        rw [hd0, add_zero] at this
        exact this.symm
      have hdiv : δ / ρ ≤ ε / ρ := by
        by_contra hgt
        push Not at hgt
        have hlt : ε < ρ * (δ / ρ) := by
          calc ε = ρ * (ε / ρ) + rem ρ ε := (div_add_rem ρ ε).symm
            _ < ρ * (ε / ρ) + ρ := ord_add_lt_add_left (rem_lt hρ ε)
            _ = ρ * Order.succ (ε / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
            _ ≤ ρ * (δ / ρ) := mul_le_mul_right (Order.succ_le_of_lt hgt) ρ
        rw [← hδ] at hlt
        exact not_le_of_gt hlt hδε
      rw [hδ]
      exact mul_le_mul_right hdiv ρ
  · rintro ⟨hγε, hγ0, hmax⟩
    apply le_antisymm
    · have hγ_eq : γ = ρ * (γ / ρ) := by
        have := div_add_rem ρ γ
        rw [hγ0, add_zero] at this
        exact this.symm
      have hdiv : γ / ρ ≤ ε / ρ := by
        by_contra hgt
        push Not at hgt
        have hlt : ε < ρ * (γ / ρ) := by
          calc ε = ρ * (ε / ρ) + rem ρ ε := (div_add_rem ρ ε).symm
            _ < ρ * (ε / ρ) + ρ := ord_add_lt_add_left (rem_lt hρ ε)
            _ = ρ * Order.succ (ε / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
            _ ≤ ρ * (γ / ρ) := mul_le_mul_right (Order.succ_le_of_lt hgt) ρ
        rw [← hγ_eq] at hlt
        exact not_le_of_gt hlt hγε
      rw [hγ_eq]
      exact mul_le_mul_right hdiv ρ
    · exact hmax (ρ * (ε / ρ)) hf0 (by rw [← fOp_zero]; exact fOp_zero_le ρ ε)
        ((rem_eq_zero_iff_dvd hρ).mpr ⟨ε / ρ, rfl⟩)

/-- Lemma 2.4 (`1 ⇒ 2`, corrected clause 2 with `σ + ξ ∈ X`). -/
theorem lemma_2_4_1_imp_2 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (hemb : IsRhoEmb ρ X h) :
    ∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ := by
  intro σ ξ hd hξ hmem
  have hσ : σ ∈ X := (lemma_2_2_3 hρ).mp hX σ ξ hd hξ hmem
  have hremσ : rem ρ σ = 0 := (rem_eq_zero_iff_dvd hρ).mpr hd
  have hrem_hσ : rem ρ (h σ) = 0 := by
    by_contra hne
    have hlt_hσ : ρ * (h σ / ρ) < h σ := by
      calc ρ * (h σ / ρ) < ρ * (h σ / ρ) + rem ρ (h σ) :=
            ord_lt_add_of_pos_right (pos_iff_ne_zero.mpr hne)
        _ = h σ := div_add_rem ρ (h σ)
    have hσ_eq : σ = ρ * (σ / ρ) := by
      have := div_add_rem ρ σ
      rw [hremσ, add_zero] at this
      exact this.symm
    have h0_eq : fOp ρ 0 (h σ) = ρ * (h σ / ρ) := fOp_zero ρ (h σ)
    have h0_lt : fOp ρ 0 (h σ) < h σ := h0_eq.symm ▸ hlt_hσ
    have h0_self : fOp ρ 0 σ = σ := by
      rw [fOp_zero]; exact hσ_eq.symm
    have hiff := hemb.2 σ hσ σ hσ 0 hρ
    rw [hiff.mp h0_self] at h0_lt
    exact lt_irrefl _ h0_lt
  have hd_hσ : ρ ∣ h σ := (rem_eq_zero_iff_dvd hρ).mp hrem_hσ
  refine ⟨?_, hd_hσ⟩
  have hf : fOp ρ ξ σ = σ + ξ := by simp [fOp, hremσ]
  have hf' : fOp ρ ξ (h σ) = h (σ + ξ) := (hemb.2 σ hσ (σ + ξ) hmem ξ hξ).mp hf
  simpa [fOp, hrem_hσ] using hf'.symm

/-- Lemma 2.4 (`2 ⇒ 3`, corrected clause 2 with `σ + ξ ∈ X`). -/
theorem lemma_2_4_2_imp_3 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (h2 : ∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ) :
    IsRhoClosed ρ (h '' X) ∧ ∀ α ∈ X, rem ρ α = rem ρ (h α) := by
  have hrem_eq : ∀ α ∈ X, rem ρ α = rem ρ (h α) := by
    intro α hα
    have hsplit : ρ * (α / ρ) + rem ρ α = α := div_add_rem ρ α
    have hmem : ρ * (α / ρ) + rem ρ α ∈ X := by rwa [hsplit]
    obtain ⟨hh, ⟨δ, hδ⟩⟩ := h2 (ρ * (α / ρ)) (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) hmem
    rw [hsplit, hδ] at hh
    exact (div_rem_unique (rem_lt hρ α) hh).2
  refine ⟨?_, hrem_eq⟩
  rw [lemma_2_2_3 hρ]
  rintro σ ξ hd hξ ⟨α, hαX, hαeq⟩
  have hsplit : ρ * (α / ρ) + rem ρ α = α := div_add_rem ρ α
  have hmem : ρ * (α / ρ) + rem ρ α ∈ X := by rwa [hsplit]
  have hτX : ρ * (α / ρ) ∈ X :=
    (lemma_2_2_3 hρ).mp hX (ρ * (α / ρ)) (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) hmem
  obtain ⟨hh, hd_hτ⟩ := h2 (ρ * (α / ρ)) (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) hmem
  rw [hsplit] at hh
  have heq : σ + ξ = h (ρ * (α / ρ)) + rem ρ α := hαeq.symm.trans hh
  obtain ⟨δ₁, hδ₁⟩ := hd
  obtain ⟨δ₂, hδ₂⟩ := hd_hτ
  have hσeq : σ = h (ρ * (α / ρ)) := by
    rw [hδ₁, hδ₂] at heq
    have hd_eq : δ₂ = (ρ * δ₁ + ξ) / ρ := (div_rem_unique (rem_lt hρ α) heq).1
    have hd_eq1 : δ₁ = (ρ * δ₁ + ξ) / ρ := (ord_mul_add_div hρ hξ).symm
    rw [hδ₁, hδ₂]
    congr 1
    exact hd_eq1.trans hd_eq.symm
  exact ⟨ρ * (α / ρ), hτX, hσeq.symm⟩

/-- Lemma 2.4 (`3 ⇒ 1`). -/
theorem lemma_2_4_3_imp_1 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (hmono : StrictMonoOn h X)
    (h3 : IsRhoClosed ρ (h '' X) ∧ ∀ α ∈ X, rem ρ α = rem ρ (h α)) :
    IsRhoEmb ρ X h := by
  refine ⟨hmono, ?_⟩
  intro α hα β hβ ξ hξ
  rw [fOp_eq_iff_rem hρ hξ, fOp_eq_iff_rem hρ hξ]
  have hrmα : rem ρ α = rem ρ (h α) := h3.2 α hα
  have hrmβ : rem ρ β = rem ρ (h β) := h3.2 β hβ
  have hle_iff : ∀ x ∈ X, ∀ y ∈ X, x ≤ y ↔ h x ≤ h y :=
    fun x hx y hy => (hmono.le_iff_le hx hy).symm
  have hgreat : ∀ x ∈ X, ∀ y ∈ X,
      x = ρ * (y / ρ) ↔ h x = ρ * (h y / ρ) := by
    intro x hx y hy
    rw [isGreatest_dvd_le hρ hX hy hx,
        isGreatest_dvd_le hρ h3.1 ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩]
    constructor
    · rintro ⟨hxy, hrx, hmax⟩
      refine ⟨(hle_iff x hx y hy).mp hxy, (h3.2 x hx).symm.trans hrx, ?_⟩
      rintro _ ⟨z, hz, rfl⟩ hzy hrz
      exact (hle_iff z hz x hx).mp (hmax z hz ((hle_iff z hz y hy).mpr hzy) ((h3.2 z hz).trans hrz))
    · rintro ⟨hxy, hrx, hmax⟩
      refine ⟨(hle_iff x hx y hy).mpr hxy, (h3.2 x hx).trans hrx, ?_⟩
      intro z hz hzy hrz
      exact (hle_iff z hz x hx).mpr
        (hmax (h z) ⟨z, hz, rfl⟩ ((hle_iff z hz y hy).mp hzy) ((h3.2 z hz).symm.trans hrz))
  rw [hrmα, hrmβ, hgreat α hα β hβ, hgreat β hβ α hα]

/-- Lemma 2.4 (full equivalence, with corrected clause 2). -/
theorem lemma_2_4_tfae {ρ : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (hmono : StrictMonoOn h X) :
    (IsRhoEmb ρ X h ↔
      (∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ)) ∧
    ((∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ) ↔
      (IsRhoClosed ρ (h '' X) ∧ ∀ α ∈ X, rem ρ α = rem ρ (h α))) :=
  ⟨⟨lemma_2_4_1_imp_2 hρ hX, fun h2 => lemma_2_4_3_imp_1 hρ hX hmono (lemma_2_4_2_imp_3 hρ hX h2)⟩,
   ⟨lemma_2_4_2_imp_3 hρ hX, fun h3 => lemma_2_4_1_imp_2 hρ hX (lemma_2_4_3_imp_1 hρ hX hmono h3)⟩⟩

/-- Counterexample to the **printed typo** in Carlson (2016) Part I, Lemma 2.4(2),
where `σ + ξ ∈ X` is misprinted as `σ + ρ ∈ X`: for `ρ = ω`, `X = {0, 1}` is `ω`-closed,
`h(0) = 0`, `h(1) = ω` is strictly increasing on `X`, the printed clause `(2)` holds vacuously
(since `σ + ω ∉ {0, 1}`), yet `rem ω 1 = 1 ≠ 0 = rem ω (h 1)` so `h` is not an `R_ω`-embedding. -/
theorem lemma_2_4_typo_counterexample :
    ∃ (ρ : Ordinal.{0}) (X : Set Ordinal.{0}) (h : Ordinal.{0} → Ordinal.{0}),
      AddIndec ρ ∧
      IsRhoClosed ρ X ∧
      StrictMonoOn h X ∧
      (∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ρ ∈ X → h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ) ∧
      ¬ IsRhoEmb ρ X h := by
  have h1ω : (1 : Ordinal.{0}) < ω := by simp
  have hXclosed : IsRhoClosed ω ({0, 1} : Set Ordinal.{0}) := by
    rw [lemma_2_2_3 omega0_pos]
    intro σ ξ hd _ hmem
    rcases hmem with h0 | h1
    · exact Or.inl (add_eq_zero_iff.mp h0).1
    · left
      by_contra hne
      obtain ⟨δ, rfl⟩ := hd
      have hδne : δ ≠ 0 := by intro hz; simp [hz] at hne
      have hωle : ω ≤ ω * δ := by
        calc ω = ω * 1 := (mul_one ω).symm
          _ ≤ ω * δ := mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hδne)) ω
      have hle : ω ≤ ω * δ + ξ := le_trans hωle le_self_add
      rw [h1] at hle
      exact not_le_of_gt h1ω hle
  refine ⟨ω, {0, 1}, fun α => if α = 0 then 0 else ω, ?_, hXclosed, ?_, ?_, ?_⟩
  · refine ⟨omega0_pos, fun α β hα hβ => ?_⟩
    obtain ⟨n, rfl⟩ := lt_omega0.mp hα
    obtain ⟨m, rfl⟩ := lt_omega0.mp hβ
    rw [← Nat.cast_add]
    exact Ordinal.natCast_lt_omega0 (n + m)
  · intro a ha b hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · simp [omega0_pos]
    · exact absurd hab (not_lt_of_ge zero_le)
    · exact absurd hab (lt_irrefl _)
  · intro σ ξ _ _ hmem
    exfalso
    rcases hmem with h0 | h1
    · have : ω ≤ σ + ω := le_add_self
      rw [h0] at this
      exact not_le_of_gt omega0_pos this
    · have : ω ≤ σ + ω := le_add_self
      rw [h1] at this
      exact not_le_of_gt h1ω this
  · intro hemb
    have h2 := lemma_2_4_1_imp_2 omega0_pos hXclosed hemb 0 1 ⟨0, by simp⟩ h1ω (by simp)
    have hbad : ω = 1 := by simpa using h2.1
    exact absurd hbad (ne_of_gt h1ω)

/-! ### Lemma 2.5 (unique extension from indecomposables) -/

/-- Lemma 2.5: If `X` is `ρ`-closed and `h` maps `{α ∈ X | ρ ∣ α}` strictly monotonically
into `{α | ρ ∣ α}`, then there is a unique (on `X`) extension `h⁺` which is an
`R_ρ`-embedding of `X` into `Ord`. -/
theorem lemma_2_5 {ρ : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (hmono : StrictMonoOn h (X ∩ {α | ρ ∣ α}))
    (hdvd : ∀ α ∈ X, ρ ∣ α → ρ ∣ h α) :
    ∃ h' : Ordinal.{u} → Ordinal.{u},
      IsRhoEmb ρ X h' ∧
      (∀ α ∈ X, ρ ∣ α → h' α = h α) ∧
      (∀ g : Ordinal.{u} → Ordinal.{u},
        IsRhoEmb ρ X g → (∀ α ∈ X, ρ ∣ α → g α = h α) →
        ∀ α ∈ X, g α = h' α) := by
  let h' : Ordinal.{u} → Ordinal.{u} := fun α => h (ρ * (α / ρ)) + rem ρ α
  have hmem_base : ∀ α ∈ X, ρ * (α / ρ) ∈ X := fun α hα => by
    rw [← fOp_zero]
    exact (lemma_2_2_3_f0 hρ).mp hX α hα
  have h'mono : StrictMonoOn h' X := by
    intro α hα β hβ hab
    change h (ρ * (α / ρ)) + rem ρ α < h (ρ * (β / ρ)) + rem ρ β
    have hα_b : ρ * (α / ρ) ∈ X ∩ {x | ρ ∣ x} := ⟨hmem_base α hα, ⟨α / ρ, rfl⟩⟩
    have hβ_b : ρ * (β / ρ) ∈ X ∩ {x | ρ ∣ x} := ⟨hmem_base β hβ, ⟨β / ρ, rfl⟩⟩
    by_cases hdiv : α / ρ = β / ρ
    · have hrlt : rem ρ α < rem ρ β := by
        have h'ab := hab
        rw [← div_add_rem ρ α, ← div_add_rem ρ β, hdiv] at h'ab
        exact (add_lt_add_iff_left _).mp h'ab
      rw [hdiv]
      exact ord_add_lt_add_left hrlt
    · have hdiv_lt : α / ρ < β / ρ := by
        by_contra hge
        push Not at hge
        have hgt : β / ρ < α / ρ := lt_of_le_of_ne hge (Ne.symm hdiv)
        have hlt : β < α := by
          calc β = ρ * (β / ρ) + rem ρ β := (div_add_rem ρ β).symm
            _ < ρ * (β / ρ) + ρ := ord_add_lt_add_left (rem_lt hρ β)
            _ = ρ * Order.succ (β / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
            _ ≤ ρ * (α / ρ) := mul_le_mul_right (Order.succ_le_of_lt hgt) ρ
            _ ≤ ρ * (α / ρ) + rem ρ α := le_self_add
            _ = α := div_add_rem ρ α
        exact not_lt_of_gt hlt hab
      have hblt : ρ * (α / ρ) < ρ * (β / ρ) := (ord_mul_lt_mul_iff_left hρ).mpr hdiv_lt
      have hhb : h (ρ * (α / ρ)) < h (ρ * (β / ρ)) := hmono hα_b hβ_b hblt
      obtain ⟨δ₁, hδ₁⟩ := hdvd _ hα_b.1 hα_b.2
      obtain ⟨δ₂, hδ₂⟩ := hdvd _ hβ_b.1 hβ_b.2
      have hδ_lt : δ₁ < δ₂ := by
        rw [hδ₁, hδ₂] at hhb
        exact (ord_mul_lt_mul_iff_left hρ).mp hhb
      calc h (ρ * (α / ρ)) + rem ρ α
          < h (ρ * (α / ρ)) + ρ := ord_add_lt_add_left (rem_lt hρ α)
        _ = ρ * Order.succ δ₁ := by rw [hδ₁, ← mul_add_one, Order.succ_eq_add_one]
        _ ≤ ρ * δ₂ := mul_le_mul_right (Order.succ_le_of_lt hδ_lt) ρ
        _ = h (ρ * (β / ρ)) := hδ₂.symm
        _ ≤ h (ρ * (β / ρ)) + rem ρ β := le_self_add
  have h'2 : ∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ X → h' (σ + ξ) = h' σ + ξ ∧ ρ ∣ h' σ := by
    intro σ ξ hd hξ hmem
    obtain ⟨δ, rfl⟩ := hd
    have hσX : ρ * δ ∈ X := (lemma_2_2_3 hρ).mp hX (ρ * δ) ξ ⟨δ, rfl⟩ hξ hmem
    have h1 : (ρ * δ + ξ) / ρ = δ := ord_mul_add_div hρ hξ
    have h2 : rem ρ (ρ * δ + ξ) = ξ := ord_mul_add_mod hξ
    have h0 : rem ρ (ρ * δ) = 0 := (rem_eq_zero_iff_dvd hρ).mpr ⟨δ, rfl⟩
    have hd0 : (ρ * δ) / ρ = δ := by simpa using ord_mul_add_div (δ := δ) hρ hρ
    refine ⟨?_, ?_⟩
    · simp [h', h1, h2, h0, hd0]
    · simp [h', h0, hd0]
      exact hdvd _ hσX ⟨δ, rfl⟩
  have h'emb : IsRhoEmb ρ X h' :=
    lemma_2_4_3_imp_1 hρ hX h'mono (lemma_2_4_2_imp_3 hρ hX h'2)
  refine ⟨h', h'emb, ?_, ?_⟩
  · intro α hα hd
    have h0 : rem ρ α = 0 := (rem_eq_zero_iff_dvd hρ).mpr hd
    have hα_eq : ρ * (α / ρ) = α := by
      have := div_add_rem ρ α; rw [h0, add_zero] at this; exact this
    simp [h', h0, hα_eq]
  · intro g hg heq α hα
    have hsplit : ρ * (α / ρ) + rem ρ α = α := div_add_rem ρ α
    have hmem : ρ * (α / ρ) + rem ρ α ∈ X := by rwa [hsplit]
    have hg2 := (lemma_2_4_1_imp_2 hρ hX hg (ρ * (α / ρ)) (rem ρ α)
      ⟨α / ρ, rfl⟩ (rem_lt hρ α) hmem).1
    rw [hsplit] at hg2
    rw [hg2, heq (ρ * (α / ρ)) (hmem_base α hα) ⟨α / ρ, rfl⟩]

/-! ### Lemma 2.6 (final-segment isomorphisms) -/

/-- Lemma 2.6(1): For any ordinal `α`, `[ρ · α, ∞) ≅ Ord` as substructures of `R_ρ`. -/
theorem lemma_2_6_1 {ρ : Ordinal.{u}} (hρ : 0 < ρ) (α : Ordinal.{u}) :
    let h : Ordinal.{u} → Ordinal.{u} := fun β => ρ * α + β
    IsRhoEmb ρ Set.univ h ∧ h '' Set.univ = Set.Ici (ρ * α) := by
  intro h
  have hmono : StrictMonoOn h Set.univ := fun _ _ _ _ hab => ord_add_lt_add_left hab
  have hclosed_univ : IsRhoClosed ρ Set.univ := fun _ _ _ _ _ _ _ => Set.mem_univ _
  have h2 : ∀ σ ξ, ρ ∣ σ → ξ < ρ → σ + ξ ∈ (Set.univ : Set Ordinal.{u}) →
      h (σ + ξ) = h σ + ξ ∧ ρ ∣ h σ := by
    rintro σ ξ ⟨δ, rfl⟩ _ _
    refine ⟨by simp [h, add_assoc], ⟨α + δ, by simp [h, mul_add]⟩⟩
  refine ⟨lemma_2_4_3_imp_1 hρ hclosed_univ hmono (lemma_2_4_2_imp_3 hρ hclosed_univ h2), ?_⟩
  ext y
  constructor
  · rintro ⟨β, _, rfl⟩
    exact le_self_add (a := ρ * α) (b := β)
  · intro hy
    exact ⟨y - ρ * α, Set.mem_univ _, Ordinal.add_sub_cancel_of_le hy⟩

/-- Lemma 2.6(2): If `AddIndec ρ` and `0 < ξ < ρ`, then `[α + ξ, ∞) ≅ [1, ∞)`
as substructures of `R_ρ`. -/
theorem lemma_2_6_2 {ρ α ξ : Ordinal.{u}} (hρ : AddIndec ρ)
    (hξ0 : 0 < ξ) (hξ : ξ < ρ) :
    ∃ h : Ordinal.{u} → Ordinal.{u},
      IsRhoEmb ρ (Set.Ici (α + ξ)) h ∧ h '' Set.Ici (α + ξ) = Set.Ici 1 := by
  set ζ : Ordinal.{u} := α / ρ
  set η : Ordinal.{u} := rem ρ α
  set ξ' : Ordinal.{u} := η + ξ
  have hη : η < ρ := rem_lt hρ.pos α
  have hξ'lt : ξ' < ρ := hρ.2 η ξ hη hξ
  have hξ'pos : 0 < ξ' := lt_of_lt_of_le hξ0 (le_add_self (a := ξ) (b := η))
  have hαξ : α + ξ = ρ * ζ + ξ' := by
    change α + ξ = ρ * (α / ρ) + (rem ρ α + ξ)
    rw [← add_assoc, div_add_rem]
  have h1lt : (1 : Ordinal.{u}) < ρ := AddIndec.one_lt_of_pos_lt hξ'pos hξ'lt
  let next : Ordinal.{u} := ρ * Order.succ ζ
  have hnext_eq : next = ρ * ζ + ρ := by
    simp [next, Order.succ_eq_add_one, mul_add_one]
  let h : Ordinal.{u} → Ordinal.{u} := fun β =>
    if β < next then 1 + (β - (ρ * ζ + ξ')) else ρ + (β - next)
  have hdiv_ge_of_next : ∀ β, next ≤ β → Order.succ ζ ≤ β / ρ := by
    intro β hge
    by_contra hlt
    push Not at hlt
    have hβlt : β < next := by
      calc β = ρ * (β / ρ) + rem ρ β := (div_add_rem ρ β).symm
        _ < ρ * (β / ρ) + ρ := ord_add_lt_add_left (rem_lt hρ.pos β)
        _ = ρ * Order.succ (β / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
        _ ≤ next := mul_le_mul_right (Order.succ_le_of_lt hlt) ρ
    exact not_le_of_gt hβlt hge
  have hβ_lt_next_iff : ∀ β, ρ * ζ + ξ' ≤ β →
      (β < next ↔ β / ρ = ζ ∧ ξ' ≤ rem ρ β) := by
    intro β hβ
    constructor
    · intro hlt
      rw [hnext_eq] at hlt
      have hdiv : β / ρ = ζ := by
        have hge : ζ ≤ β / ρ := by
          by_contra hg
          push Not at hg
          have : β < ρ * ζ := by
            calc β = ρ * (β / ρ) + rem ρ β := (div_add_rem ρ β).symm
              _ < ρ * (β / ρ) + ρ := ord_add_lt_add_left (rem_lt hρ.pos β)
              _ = ρ * Order.succ (β / ρ) := by rw [← mul_add_one, Order.succ_eq_add_one]
              _ ≤ ρ * ζ := mul_le_mul_right (Order.succ_le_of_lt hg) ρ
          exact not_le_of_gt (lt_of_lt_of_le this le_self_add) hβ
        have hle : β / ρ ≤ ζ := by
          by_contra hg
          push Not at hg
          have : ρ * ζ + ρ ≤ β := by
            calc ρ * ζ + ρ = ρ * Order.succ ζ := by rw [← mul_add_one, Order.succ_eq_add_one]
              _ ≤ ρ * (β / ρ) := mul_le_mul_right (Order.succ_le_of_lt hg) ρ
              _ ≤ ρ * (β / ρ) + rem ρ β := le_self_add
              _ = β := div_add_rem ρ β
          exact not_le_of_gt hlt this
        exact le_antisymm hle hge
      refine ⟨hdiv, ?_⟩
      have hβ' := hβ
      rw [← div_add_rem ρ β, hdiv] at hβ'
      exact (add_le_add_iff_left _).mp hβ'
    · rintro ⟨hdiv, _⟩
      rw [hnext_eq, ← div_add_rem ρ β, hdiv]
      exact ord_add_lt_add_left (rem_lt hρ.pos β)
  have hval_low : ∀ β, ρ * ζ + ξ' ≤ β → β < next →
      1 ≤ h β ∧ h β < ρ ∧ rem ρ (h β) = h β := by
    intro β hβ hlt
    have hlt_sub : β - (ρ * ζ + ξ') < ρ := by
      have heq : (ρ * ζ + ξ') + (β - (ρ * ζ + ξ')) = β := Ordinal.add_sub_cancel_of_le hβ
      rw [hnext_eq] at hlt
      by_contra hge
      push Not at hge
      have h1 : (ρ * ζ + ξ') + ρ ≤ β := by
        rw [← heq]; exact ord_add_le_add_left hge
      rw [add_assoc, hρ.add_eq_self hξ'lt] at h1
      exact not_le_of_gt hlt h1
    have hh : h β = 1 + (β - (ρ * ζ + ξ')) := by simp [h, hlt]
    have hlt_ρ : h β < ρ := by rw [hh]; exact hρ.2 1 _ h1lt hlt_sub
    exact ⟨by rw [hh]; exact le_self_add, hlt_ρ, by simp [rem, Ordinal.mod_eq_of_lt hlt_ρ]⟩
  have hval_high : ∀ β, next ≤ β →
      h β = ρ * (β / ρ - ζ) + rem ρ β ∧ ρ ≤ h β ∧ rem ρ (h β) = rem ρ β := by
    intro β hge
    have hnlt : ¬ β < next := not_lt_of_ge hge
    have hh : h β = ρ + (β - next) := by simp [h, hnlt]
    have hdiv_ge : Order.succ ζ ≤ β / ρ := hdiv_ge_of_next β hge
    have hβ_sub : β - next = ρ * (β / ρ - Order.succ ζ) + rem ρ β := by
      have : β = next + (ρ * (β / ρ - Order.succ ζ) + rem ρ β) := by
        rw [← add_assoc, ← mul_add, Ordinal.add_sub_cancel_of_le hdiv_ge, div_add_rem]
      exact ord_sub_eq_of_eq_add this
    have hρ_add : ρ + ρ * (β / ρ - Order.succ ζ) = ρ * (β / ρ - ζ) := by
      have h1 : 1 + (β / ρ - Order.succ ζ) = β / ρ - ζ := by
        have : ζ + (1 + (β / ρ - Order.succ ζ)) = β / ρ := by
          rw [← add_assoc, ← Order.succ_eq_add_one, Ordinal.add_sub_cancel_of_le hdiv_ge]
        have hleζ : ζ ≤ β / ρ := le_trans (Order.le_succ ζ) hdiv_ge
        exact ord_add_left_cancel (by rw [this, Ordinal.add_sub_cancel_of_le hleζ])
      calc ρ + ρ * (β / ρ - Order.succ ζ)
          = ρ * 1 + ρ * (β / ρ - Order.succ ζ) := by rw [mul_one]
        _ = ρ * (1 + (β / ρ - Order.succ ζ)) := by rw [← mul_add]
        _ = ρ * (β / ρ - ζ) := by rw [h1]
    have heq : h β = ρ * (β / ρ - ζ) + rem ρ β := by
      rw [hh, hβ_sub, ← add_assoc, hρ_add]
    refine ⟨heq, by rw [hh]; exact le_self_add, ?_⟩
    exact (div_rem_unique (rem_lt hρ.pos β) heq).2.symm
  have hmono : StrictMonoOn h (Set.Ici (α + ξ)) := by
    intro x hx y hy hxy
    rw [hαξ] at hx hy
    by_cases hx_low : x < next <;> by_cases hy_low : y < next
    · simp only [h, hx_low, hy_low, ↓reduceIte]
      have hx' : (ρ * ζ + ξ') + (x - (ρ * ζ + ξ')) = x := Ordinal.add_sub_cancel_of_le hx
      have hy' : (ρ * ζ + ξ') + (y - (ρ * ζ + ξ')) = y := Ordinal.add_sub_cancel_of_le hy
      exact ord_add_lt_add_left (by
        by_contra hge; push Not at hge
        have h1 : (ρ * ζ + ξ') + (y - (ρ * ζ + ξ')) ≤ (ρ * ζ + ξ') + (x - (ρ * ζ + ξ')) :=
          ord_add_le_add_left hge
        rw [hx', hy'] at h1
        exact not_le_of_gt hxy h1)
    · exact lt_of_lt_of_le (hval_low x hx hx_low).2.1 (hval_high y (le_of_not_gt hy_low)).2.1
    · exact absurd (lt_trans hxy hy_low) hx_low
    · simp only [h, hx_low, hy_low, ↓reduceIte]
      have hx' : next + (x - next) = x := Ordinal.add_sub_cancel_of_le (le_of_not_gt hx_low)
      have hy' : next + (y - next) = y := Ordinal.add_sub_cancel_of_le (le_of_not_gt hy_low)
      exact ord_add_lt_add_left (by
        by_contra hge; push Not at hge
        have h1 : next + (y - next) ≤ next + (x - next) := ord_add_le_add_left hge
        rw [hx', hy'] at h1
        exact not_le_of_gt hxy h1)
  refine ⟨h, ⟨hmono, ?_⟩, ?_⟩
  · intro x hx y hy τ hτ
    rw [hαξ] at hx hy
    by_cases hx_low : x < next <;> by_cases hy_low : y < next
    · have ⟨hxd, hxr⟩ := (hβ_lt_next_iff x hx).mp hx_low
      have hx_rem_ne : rem ρ x ≠ 0 := ne_of_gt (lt_of_lt_of_le hξ'pos hxr)
      have hfx_lt : fOp ρ τ x < ρ * ζ + ξ' := by
        simp only [fOp, hx_rem_ne, ↓reduceIte, hxd]
        exact ord_lt_add_of_pos_right hξ'pos
      have hlhs : fOp ρ τ x ≠ y := ne_of_lt (lt_of_lt_of_le hfx_lt hy)
      have ⟨hhx1, hhxρ, hhx_rem⟩ := hval_low x hx hx_low
      have hhx_rem_ne : rem ρ (h x) ≠ 0 := by rw [hhx_rem]; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hhx1)
      have hfhx : fOp ρ τ (h x) = 0 := by
        simp [fOp, hhx_rem_ne, Ordinal.div_eq_zero_of_lt hhxρ]
      have ⟨hhy1, _, _⟩ := hval_low y hy hy_low
      have hrhs : fOp ρ τ (h x) ≠ h y := by
        rw [hfhx]; exact ne_of_lt (lt_of_lt_of_le zero_lt_one hhy1)
      exact ⟨fun he => absurd he hlhs, fun he => absurd he hrhs⟩
    · have ⟨hxd, hxr⟩ := (hβ_lt_next_iff x hx).mp hx_low
      have hx_rem_ne : rem ρ x ≠ 0 := ne_of_gt (lt_of_lt_of_le hξ'pos hxr)
      have hlhs : fOp ρ τ x ≠ y := by
        simp only [fOp, hx_rem_ne, ↓reduceIte, hxd]
        apply ne_of_lt
        calc ρ * ζ < ρ * ζ + ρ := ord_lt_add_of_pos_right hρ.pos
          _ = next := hnext_eq.symm
          _ ≤ y := le_of_not_gt hy_low
      have ⟨hhx1, hhxρ, hhx_rem⟩ := hval_low x hx hx_low
      have hhx_rem_ne : rem ρ (h x) ≠ 0 := by rw [hhx_rem]; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hhx1)
      have hfhx : fOp ρ τ (h x) = 0 := by
        simp [fOp, hhx_rem_ne, Ordinal.div_eq_zero_of_lt hhxρ]
      have hrhs : fOp ρ τ (h x) ≠ h y := by
        rw [hfhx]
        exact ne_of_lt (lt_of_lt_of_le hρ.pos (hval_high y (le_of_not_gt hy_low)).2.1)
      exact ⟨fun he => absurd he hlhs, fun he => absurd he hrhs⟩
    · have hfx_ge : next ≤ fOp ρ τ x := by
        have hx_ge : next ≤ x := le_of_not_gt hx_low
        have hdiv_ge : Order.succ ζ ≤ x / ρ := hdiv_ge_of_next x hx_ge
        by_cases hr : rem ρ x = 0
        · simp only [fOp, hr, ↓reduceIte]; exact le_trans hx_ge le_self_add
        · simp only [fOp, hr, ↓reduceIte]; exact mul_le_mul_right hdiv_ge ρ
      have hlhs : fOp ρ τ x ≠ y := ne_of_gt (lt_of_lt_of_le hy_low hfx_ge)
      have ⟨_, hhx_ge, _⟩ := hval_high x (le_of_not_gt hx_low)
      have hfhx_ge : ρ ≤ fOp ρ τ (h x) := by
        have hdiv_ne : h x / ρ ≠ 0 := by
          intro hz
          have : h x < ρ := by
            calc h x = ρ * (h x / ρ) + rem ρ (h x) := (div_add_rem ρ (h x)).symm
              _ = rem ρ (h x) := by simp [hz]
              _ < ρ := rem_lt hρ.pos (h x)
          exact not_le_of_gt this hhx_ge
        by_cases hr : rem ρ (h x) = 0
        · simp only [fOp, hr, ↓reduceIte]; exact le_trans hhx_ge le_self_add
        · simp only [fOp, hr, ↓reduceIte]
          calc ρ = ρ * 1 := (mul_one ρ).symm
            _ ≤ ρ * (h x / ρ) := mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hdiv_ne)) ρ
      have hrhs : fOp ρ τ (h x) ≠ h y := ne_of_gt (lt_of_lt_of_le (hval_low y hy hy_low).2.1 hfhx_ge)
      exact ⟨fun he => absurd he hlhs, fun he => absurd he hrhs⟩
    · have ⟨hhx_eq, _, hhx_rem⟩ := hval_high x (le_of_not_gt hx_low)
      have ⟨hhy_eq, _, hhy_rem⟩ := hval_high y (le_of_not_gt hy_low)
      have hxd : h x / ρ = x / ρ - ζ := (div_rem_unique (rem_lt hρ.pos x) hhx_eq).1.symm
      have hyd : h y / ρ = y / ρ - ζ := (div_rem_unique (rem_lt hρ.pos y) hhy_eq).1.symm
      have hx_div_ge : Order.succ ζ ≤ x / ρ := hdiv_ge_of_next x (le_of_not_gt hx_low)
      have hy_div_ge : Order.succ ζ ≤ y / ρ := hdiv_ge_of_next y (le_of_not_gt hy_low)
      have hdiv_iff : x / ρ = y / ρ ↔ x / ρ - ζ = y / ρ - ζ := by
        constructor
        · intro he; rw [he]
        · intro he
          have hax : ζ + (x / ρ - ζ) = x / ρ :=
            Ordinal.add_sub_cancel_of_le (le_trans (Order.le_succ ζ) hx_div_ge)
          have hay : ζ + (y / ρ - ζ) = y / ρ :=
            Ordinal.add_sub_cancel_of_le (le_trans (Order.le_succ ζ) hy_div_ge)
          rw [← hax, ← hay, he]
      rw [fOp_eq_iff_rem hρ.pos hτ, fOp_eq_iff_rem hρ.pos hτ, hhx_rem, hhy_rem, hxd, hyd]
      constructor
      · rintro (⟨hrm, hxeq⟩ | ⟨hr, hyeq⟩)
        · left
          refine ⟨hrm, ?_⟩
          have hx0 : rem ρ x = 0 := by
            rw [hxeq]; exact (rem_eq_zero_iff_dvd hρ.pos).mpr ⟨y / ρ, rfl⟩
          have h1 : ρ * (x / ρ) = ρ * (y / ρ) := by
            have hd1 := div_add_rem ρ x
            rw [hx0, add_zero] at hd1
            exact hd1.trans hxeq
          have hd_eq : x / ρ = y / ρ := (ord_mul_left_inj hρ.pos).mp h1
          rw [hhx_eq, hx0, add_zero, hdiv_iff.mp hd_eq]
        · right
          refine ⟨hr, ?_⟩
          have hy0 : rem ρ y = 0 := by
            rw [hyeq]; exact (rem_eq_zero_iff_dvd hρ.pos).mpr ⟨x / ρ, rfl⟩
          have h1 : ρ * (y / ρ) = ρ * (x / ρ) := by
            have hd1 := div_add_rem ρ y
            rw [hy0, add_zero] at hd1
            exact hd1.trans hyeq
          have hd_eq : y / ρ = x / ρ := (ord_mul_left_inj hρ.pos).mp h1
          rw [hhy_eq, hy0, add_zero, hdiv_iff.mp hd_eq.symm]
      · rintro (⟨hrm, hxeq⟩ | ⟨hr, hyeq⟩)
        · left
          refine ⟨hrm, ?_⟩
          have hx0 : rem ρ x = 0 := by
            have := (rem_eq_zero_iff_dvd hρ.pos).mpr ⟨y / ρ - ζ, hxeq⟩
            exact hhx_rem.symm.trans this
          rw [hhx_eq, hx0, add_zero] at hxeq
          have hd_eq : x / ρ = y / ρ := hdiv_iff.mpr ((ord_mul_left_inj hρ.pos).mp hxeq)
          have h1 := div_add_rem ρ x
          rw [hx0, add_zero, hd_eq] at h1
          exact h1.symm
        · right
          refine ⟨hr, ?_⟩
          have hy0 : rem ρ y = 0 := by
            have := (rem_eq_zero_iff_dvd hρ.pos).mpr ⟨x / ρ - ζ, hyeq⟩
            exact hhy_rem.symm.trans this
          rw [hhy_eq, hy0, add_zero] at hyeq
          have hd_eq : y / ρ = x / ρ := (hdiv_iff.mpr ((ord_mul_left_inj hρ.pos).mp hyeq.symm)).symm
          have h1 := div_add_rem ρ y
          rw [hy0, add_zero, hd_eq] at h1
          exact h1.symm
  · ext z
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rw [hαξ] at hβ
      by_cases hlow : β < next
      · exact (hval_low β hβ hlow).1
      · exact le_trans (le_of_lt h1lt) (hval_high β (le_of_not_gt hlow)).2.1
    · intro hz
      rw [Set.mem_Ici] at hz
      by_cases hltρ : z < ρ
      · set δ := z - 1
        have hδ_lt : δ < ρ := lt_of_le_of_lt (Ordinal.sub_le_self z 1) hltρ
        refine ⟨(ρ * ζ + ξ') + δ, ?_, ?_⟩
        · rw [Set.mem_Ici, hαξ]; exact le_self_add
        · have hlow : (ρ * ζ + ξ') + δ < next := by
            rw [hnext_eq, add_assoc]
            exact ord_add_lt_add_left (hρ.2 ξ' δ hξ'lt hδ_lt)
          simp only [h, hlow, ↓reduceIte, Ordinal.add_sub_cancel]
          exact Ordinal.add_sub_cancel_of_le hz
      · have hρle : ρ ≤ z := le_of_not_gt hltρ
        refine ⟨next + (z - ρ), ?_, ?_⟩
        · rw [Set.mem_Ici, hαξ]
          calc ρ * ζ + ξ' ≤ ρ * ζ + ρ := ord_add_le_add_left (le_of_lt hξ'lt)
            _ = next := hnext_eq.symm
            _ ≤ next + (z - ρ) := le_self_add
        · have hnlow : ¬ next + (z - ρ) < next := not_lt_of_ge le_self_add
          simp only [h, hnlow, ↓reduceIte, Ordinal.add_sub_cancel]
          exact Ordinal.add_sub_cancel_of_le hρle

/-! ### Lemma 2.7 (least moved ordinal is divisible by `ρ`) -/

/-- Lemma 2.7: If `X` is `ρ`-closed, `h` is an `R_ρ`-embedding of `X` into `Ord`,
and `α ∈ X` is the least element of `X` moved by `h`, then `ρ ∣ α`. -/
theorem lemma_2_7 {ρ α : Ordinal.{u}} {X : Set Ordinal.{u}}
    {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ) (hX : IsRhoClosed ρ X)
    (hemb : IsRhoEmb ρ X h) (hαX : α ∈ X) (hmove : h α ≠ α)
    (hmin : ∀ β ∈ X, β < α → h β = β) : ρ ∣ α := by
  by_contra hndvd
  have hrem_ne : rem ρ α ≠ 0 := mt (rem_eq_zero_iff_dvd hρ).mp hndvd
  have hrem_pos : 0 < rem ρ α := pos_iff_ne_zero.mpr hrem_ne
  set σ : Ordinal.{u} := ρ * (α / ρ)
  have hσ_lt : σ < α := by
    calc σ < σ + rem ρ α := ord_lt_add_of_pos_right hrem_pos
      _ = α := div_add_rem ρ α
  have hσ_eq : σ + rem ρ α = α := div_add_rem ρ α
  have hσX : σ ∈ X := (lemma_2_2_3 hρ).mp hX σ (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) (by rwa [hσ_eq])
  have hfix : h σ = σ := hmin σ hσX hσ_lt
  have h2 := (lemma_2_4_1_imp_2 hρ hX hemb σ (rem ρ α) ⟨α / ρ, rfl⟩ (rem_lt hρ α) (by rwa [hσ_eq])).1
  rw [hσ_eq, hfix, hσ_eq] at h2
  exact hmove h2

/-! ### Definition 2.8 & Lemma 2.9 (`ρ`-coverings) -/

/-- Definition 2.8: `h : X → Ord` is a `ρ`-covering of `X` in `(Ord, f_ξ^ρ, ≤, r1, r2)`. -/
def IsRhoCovering (ρ : Ordinal.{u}) (r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop)
    (X : Set Ordinal.{u}) (h : Ordinal.{u} → Ordinal.{u}) : Prop :=
  IsRhoClosed ρ X ∧
  IsRhoEmb ρ X h ∧
  ∀ α ∈ X, ∀ β ∈ X, (r1 α β → r1 (h α) (h β)) ∧ (r2 α β → r2 (h α) (h β))

/-- Definition 2.8 (set form): `Y` is a `ρ`-covering of `X` iff some `ρ`-covering of `X`
has image `Y`. -/
def IsRhoCoveringSet (ρ : Ordinal.{u}) (r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop)
    (Y X : Set Ordinal.{u}) : Prop :=
  ∃ h, IsRhoCovering ρ r1 r2 X h ∧ h '' X = Y

/-- Lemma 2.9(3): The range of a `ρ`-covering is `ρ`-closed. -/
theorem lemma_2_9_3 {ρ : Ordinal.{u}} {r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop}
    {X : Set Ordinal.{u}} {h : Ordinal.{u} → Ordinal.{u}} (hρ : 0 < ρ)
    (hc : IsRhoCovering ρ r1 r2 X h) : IsRhoClosed ρ (h '' X) :=
  (lemma_2_4_2_imp_3 hρ hc.1 (lemma_2_4_1_imp_2 hρ hc.1 hc.2.1)).1

/-- Lemma 2.9(1): The composition of `ρ`-coverings is a `ρ`-covering. -/
theorem lemma_2_9_1 {ρ : Ordinal.{u}} {r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop}
    {X Y : Set Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
    (hf : IsRhoCovering ρ r1 r2 X f) (himg : f '' X ⊆ Y)
    (hg : IsRhoCovering ρ r1 r2 Y g) :
    IsRhoCovering ρ r1 r2 X (g ∘ f) := by
  refine ⟨hf.1, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      exact hg.2.1.1 (himg ⟨a, ha, rfl⟩) (himg ⟨b, hb, rfl⟩) (hf.2.1.1 ha hb hab)
    · intro α hα β hβ ξ hξ
      exact (hf.2.1.2 α hα β hβ ξ hξ).trans
        (hg.2.1.2 (f α) (himg ⟨α, hα, rfl⟩) (f β) (himg ⟨β, hβ, rfl⟩) ξ hξ)
  · intro α hα β hβ
    have hfα : f α ∈ Y := himg ⟨α, hα, rfl⟩
    have hfβ : f β ∈ Y := himg ⟨β, hβ, rfl⟩
    exact ⟨fun h1 => (hg.2.2 _ hfα _ hfβ).1 ((hf.2.2 _ hα _ hβ).1 h1),
           fun h2 => (hg.2.2 _ hfα _ hfβ).2 ((hf.2.2 _ hα _ hβ).2 h2)⟩

/-- Lemma 2.9(2): Transitivity of `ρ`-covering between sets. -/
theorem lemma_2_9_2 {ρ : Ordinal.{u}} {r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop}
    {X Y Z : Set Ordinal.{u}}
    (hXY : IsRhoCoveringSet ρ r1 r2 X Y) (hYZ : IsRhoCoveringSet ρ r1 r2 Y Z) :
    IsRhoCoveringSet ρ r1 r2 X Z := by
  obtain ⟨g, hg, hgimg⟩ := hXY
  obtain ⟨f, hf, hfimg⟩ := hYZ
  refine ⟨g ∘ f, lemma_2_9_1 hf (by rw [hfimg]) hg, ?_⟩
  rw [Set.image_comp, hfimg, hgimg]

/-! ### `R1Calculator` `< ε₀` corroborations (`ρ = 1`, pure `R₂`) -/

section SubEps0Checks

open R1Calculator

private def noteZero : NONote := ⟨ONote.zero, by decide⟩
private def noteOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def noteTwo : NONote := ⟨ONote.oadd ONote.zero 2 ONote.zero, by decide⟩
private def noteOmega : NONote := ⟨ONote.oadd noteOne.val 1 ONote.zero, by decide⟩
private def noteOmegaPlus1 : NONote := ⟨ONote.oadd noteOne.val 1 noteOne.val, by decide⟩
private def noteOmegaPlus2 : NONote := ⟨ONote.oadd noteOne.val 1 noteTwo.val, by decide⟩
private def noteOmegaSq : NONote := ⟨ONote.oadd noteTwo.val 1 ONote.zero, by decide⟩
private def noteOmegaSqPlus1 : NONote := ⟨ONote.oadd noteTwo.val 1 noteOne.val, by decide⟩
private def noteOmegaSqPlus2 : NONote := ⟨ONote.oadd noteTwo.val 1 noteTwo.val, by decide⟩

theorem r1_endpoint_zero : endpoint noteZero.val = noteZero.val := by decide
theorem r1_endpoint_one : endpoint noteOne.val = noteOne.val := by decide
theorem r1_endpoint_omega : endpoint noteOmega.val = noteOmegaPlus1.val := by decide
theorem r1_interval_omega_omegaPlus1 : intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1_interval_omega_omegaPlus2 : intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1_endpoint_omegaSq : endpoint noteOmegaSq.val = noteOmegaSqPlus2.val := by decide
theorem r1_interval_omegaSq_omegaSqPlus1 : intervalCheck noteOmegaSq noteOmegaSqPlus1 = true := by decide
theorem r1_interval_omegaSq_omegaSqPlus2 : intervalCheck noteOmegaSq noteOmegaSqPlus2 = true := by decide

end SubEps0Checks

/-! ### Axiom audit -/

#print axioms AddIndec.add_eq_self
#print axioms def_2_3_unique
#print axioms fOp_of_mul_add
#print axioms lemma_2_2_1
#print axioms lemma_2_2_2
#print axioms lemma_2_2_3
#print axioms lemma_2_2_3_f0
#print axioms lemma_2_2_4_sUnion
#print axioms lemma_2_2_4_sInter
#print axioms lemma_2_2_5
#print axioms lemma_2_2_6
#print axioms lemma_2_2_7
#print axioms lemma_2_2_8
#print axioms lemma_2_4_1_imp_2
#print axioms lemma_2_4_2_imp_3
#print axioms lemma_2_4_3_imp_1
#print axioms lemma_2_4_tfae
#print axioms lemma_2_4_typo_counterexample
#print axioms lemma_2_5
#print axioms lemma_2_6_1
#print axioms lemma_2_6_2
#print axioms lemma_2_7
#print axioms lemma_2_9_1
#print axioms lemma_2_9_2
#print axioms lemma_2_9_3
#print axioms r1_endpoint_omega
#print axioms r1_interval_omega_omegaPlus1
#print axioms r1_interval_omega_omegaPlus2
#print axioms r1_endpoint_omegaSq
#print axioms r1_interval_omegaSq_omegaSqPlus2

end LogicUnity.CrossRepo.RnCarlson2016Part1Sec2
