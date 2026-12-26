-- Origin: logic-unity, module LogicUnity.CrossRepo.RnCarlson2016Part1Sec2; 347 of 1126 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Ordinal.Notation

/-! # RnCarlson2016Part1Sec2

33 of the 73 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnCarlson2016Part1Sec2:
`AddIndec`, `AddIndec.pos`, `AddIndec.ne_zero`, `AddIndec.add_eq_self`, `rem`, `rem_lt`, `div_add_rem`,
`rem_eq_zero_iff_dvd`, `div_rem_unique`, `fOp`, `fOp_of_mul_add`, `fOp_zero`, `fOp_zero_eq_self_iff_dvd`,
`fOp_zero_le`, `IsRhoClosed`, `lemma_2_2_3`, `lemma_2_2_3_f0`, `lemma_2_2_4_union`, `IsRhoEmb`,
`fOp_eq_iff_rem` and 6 more.
-/

namespace LogicUnity.CrossRepo.RnCarlson2016Part1Sec2

universe u

open Ordinal

private lemma ord_add_lt_add_left {a b c : Ordinal.{u}} (h : b < c) : a + b < a + c :=
  (add_lt_add_iff_left a).mpr h

private lemma ord_add_le_add_left {a b c : Ordinal.{u}} (h : b ≤ c) : a + b ≤ a + c :=
  (add_le_add_iff_left a).mpr h

private lemma ord_lt_add_of_pos_right {a b : Ordinal.{u}} (h : 0 < b) : a < a + b := by
  simpa using ord_add_lt_add_left (a := a) h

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

/-- A set `X` of ordinals is closed in `R_ρ` iff whenever `α ∈ X`, `ξ < ρ`, `β < α`,
and `f_ξ^ρ(β) = α`, we have `β ∈ X`. -/
def IsRhoClosed (ρ : Ordinal.{u}) (X : Set Ordinal.{u}) : Prop :=
  ∀ α ∈ X, ∀ ξ < ρ, ∀ β < α, fOp ρ ξ β = α → β ∈ X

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

/-- Lemma 2.2(4): Binary union of `ρ`-closed sets is `ρ`-closed. -/
theorem lemma_2_2_4_union {ρ : Ordinal.{u}} {X Y : Set Ordinal.{u}}
    (hX : IsRhoClosed ρ X) (hY : IsRhoClosed ρ Y) : IsRhoClosed ρ (X ∪ Y) := by
  intro α hα ξ hξ β hβlt hβeq
  rcases hα with hαX | hαY
  · exact Or.inl (hX α hαX ξ hξ β hβlt hβeq)
  · exact Or.inr (hY α hαY ξ hξ β hβlt hβeq)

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

/-- Definition 2.8: `h : X → Ord` is a `ρ`-covering of `X` in `(Ord, f_ξ^ρ, ≤, r1, r2)`. -/
def IsRhoCovering (ρ : Ordinal.{u}) (r1 r2 : Ordinal.{u} → Ordinal.{u} → Prop)
    (X : Set Ordinal.{u}) (h : Ordinal.{u} → Ordinal.{u}) : Prop :=
  IsRhoClosed ρ X ∧
  IsRhoEmb ρ X h ∧
  ∀ α ∈ X, ∀ β ∈ X, (r1 α β → r1 (h α) (h β)) ∧ (r2 α β → r2 (h α) (h β))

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

end LogicUnity.CrossRepo.RnCarlson2016Part1Sec2
