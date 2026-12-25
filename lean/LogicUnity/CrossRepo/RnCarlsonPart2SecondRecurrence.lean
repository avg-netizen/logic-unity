import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import R1Calculator

/-!
# Carlson (2016) *Structural Properties of `R₂`, Part II*, §4: Theorem 4.4
# (The Second Recurrence Theorem for `≤₂`)

Clean-room Lean 4 formalization of **Theorem 4.4** (all three cases: `η = 0`, successor
`η = η' + 1`, and limit `η`, together with the full transfinite-induction statement) of
Timothy J. Carlson, *Structural Properties of `R₂`, Part II*, §4 (pp. 21–28).

Lemmas 4.1, 4.2, and 4.3 are already formalized in the unintegrated inbox deliverable
`2026-12-16-RnCarlsonPart2OrderReduction.lean`; to stay standalone and avoid duplicating them,
`Thm44Context` packages those three lemmas alongside the minimal Part I (§§3, 5, 6, 8) and
Part II (§§2–3) prerequisites actually invoked in the proof of Theorem 4.4.

## Scope & Honest Grading

All theorems are kernel-checked in Lean 4 with only standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), **conditional on `Thm44Context`**.
**This record has no instance** (`RoadEmptyHypotheses.thm44_empty`), so they say nothing as they stand.
No `sorry`, no `native_decide`, no repository files edited.
-/

namespace LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence

open Ordinal Order

abbrev O := Ordinal.{0}

/-! ### 1. Ordinal Decomposition & Helper Predicates -/

def IsSuccMul (α x : O) : Prop := ∃ δ : O, x = α * (δ + 1)

def AddIndecomp (σ : O) : Prop :=
  0 < σ ∧ ∀ ⦃a b : O⦄, a < σ → b < σ → a + b < σ

theorem AddIndecomp.of_epsilon {α : O} (hα : (ω : O) ^ α = α) : AddIndecomp α := by
  have hpos : 0 < α := by
    rw [← hα]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  refine ⟨hpos, fun a b ha hb => ?_⟩
  rw [← hα] at ha hb ⊢
  exact Ordinal.isPrincipal_add_omega0_opow α ha hb

/-- Every ordinal `η` decomposes as `lam + n` with `ω ∣ lam` and `n : ℕ`. -/
theorem exists_mul_omega_add_nat (η : O) :
    ∃ (lam : O) (n : ℕ), (ω : O) ∣ lam ∧ η = lam + n := by
  let q := η / (ω : O)
  let r := η % (ω : O)
  have hdiv : (ω : O) * q + r = η := Ordinal.div_add_mod η (ω : O)
  have hr : r < (ω : O) := Ordinal.mod_lt η Ordinal.omega0_pos.ne'
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hr
  exact ⟨(ω : O) * q, n, ⟨q, rfl⟩, by rw [← hn, hdiv]⟩

theorem isSuccMul_add_self {α δ : O} : IsSuccMul α (α * δ + α) :=
  ⟨δ, by rw [mul_add_one]⟩

theorem not_isSuccMul_zero {α : O} (hα : 0 < α) : ¬ IsSuccMul α 0 := by
  rintro ⟨δ, h⟩
  have hpos : 0 < α * (δ + 1) := mul_pos hα (lt_of_le_of_lt zero_le (Order.lt_succ δ))
  exact hpos.ne' h.symm

/-- If `IsSuccMul α (α * δ + γ)` with `γ < α`, then `γ = 0` and `δ` is a successor. -/
theorem isSuccMul_iff_of_add {α δ γ : O} (hα : 0 < α) (hγ : γ < α) :
    IsSuccMul α (α * δ + γ) ↔ γ = 0 ∧ ∃ δ' : O, δ = δ' + 1 := by
  constructor
  · rintro ⟨δ', h⟩
    have h1 : (α * δ + γ) / α = δ := by
      apply le_antisymm
      · have hlt : α * δ + γ < α * (δ + 1) := by
          rw [mul_add_one]; exact (add_lt_add_iff_left _).2 hγ
        exact Order.le_of_lt_succ ((Ordinal.lt_mul_iff_div_lt hα.ne').1 hlt)
      · exact (Ordinal.mul_le_iff_le_div hα.ne').1 le_self_add
    have h2 : (α * (δ' + 1)) / α = δ' + 1 :=
      Ordinal.mul_div_cancel (δ' + 1) hα.ne'
    have hδ : δ = δ' + 1 := by rw [← h1, h, h2]
    subst hδ
    have hγ0 : γ = 0 :=
      add_left_cancel (show α * (δ' + 1) + γ = α * (δ' + 1) + 0 by rw [add_zero]; exact h)
    exact ⟨hγ0, δ', rfl⟩
  · rintro ⟨rfl, δ', rfl⟩
    exact ⟨δ', by simp⟩

/-! ### 2. `Thm44Context`: Minimal Interface for Carlson (2016) Part II, Theorem 4.4 -/

/-- Context packaging Carlson's prerequisite results for Theorem 4.4, including Lemmas 4.1–4.3
(proved separately in `2026-12-16-RnCarlsonPart2OrderReduction.lean`). -/
structure Thm44Context where
  ρ : O
  α : O
  ρ_indecomp : AddIndecomp ρ
  α_eps : (ω : O) ^ α = α
  ρ_lt_α : ρ < α
  le_ρ : ℕ → O → O → Prop
  le_α : ℕ → O → O → Prop
  κ : O → O
  κ_α : O → O
  ν : O → O
  θ₁ : WithTop O
  θ₁_α : WithTop O
  θ₂ : WithTop O
  α_succ_le_θ₁ : ((α + 1 : O) : WithTop O) ≤ θ₁
  iota : O → O → O
  phi : O → O → O
  J : O → Set O
  JBar : O → Set O
  I_α : O → Set O
  maxI : O → O
  κ_α_pos : 0 < κ_α α
  ν_nat : ∀ m : ℕ, ν m = κ_α α * (m + 1 : O)
  ν_succ_eq : ∀ {ξ : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    ∃ δ : O, ν (ξ + 1) = ν ξ + κ_α α * (δ + 1)
  θ₂_inf_or_addIndec : θ₂ = ⊤ ∨ ∃ θ : O, θ₂ = ((θ + 1 : O) : WithTop O) ∧
    (ω : O) ≤ θ ∧ AddIndecomp θ
  dom_succ_mul_of_mem : ∀ {ξ δ : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    ν (ξ + 1) = ν ξ + κ_α α * δ →
    ∀ σ : O, (iota ξ σ ∈ JBar ξ ↔ σ ≤ α * δ)
  J_mem_succ_iff : ∀ {ξ x : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    (x ∈ J ξ ↔ ν ξ ≤ x ∧ x < ν (ξ + 1))
  JBar_mem_succ_iff : ∀ {ξ x : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    (x ∈ JBar ξ ↔ ν ξ ≤ x ∧ x ≤ ν (ξ + 1))
  JBar_eq_J_of_top : ∀ {ξ : O}, ((ξ + 1 : O) : WithTop O) = θ₂ → JBar ξ = J ξ
  J_downward : ∀ {ξ x y : O}, ((ξ + 1 : O) : WithTop O) = θ₂ →
    ν ξ ≤ x → x ≤ y → y ∈ J ξ → x ∈ J ξ
  iota_mul : ∀ (ξ δ : O), iota ξ (α * δ) = ν ξ + κ_α α * δ
  iota_strictMono : ∀ ξ : O, StrictMono (iota ξ)
  I_α_zero_max : maxI 0 = 0
  I_α_self_max : maxI α = α
  maxI_add : ∀ {β γ : O}, ((β + γ : O) : WithTop O) < θ₁_α → maxI (β + γ) = maxI β + maxI γ
  maxI_of_lt_α : ∀ {γ : O}, γ < α → maxI γ = γ
  maxI_spec : ∀ {β : O}, (β : WithTop O) < θ₁_α →
    (maxI β ∈ I_α β ∧ ∀ x ∈ I_α β, x ≤ maxI β) ∨
    (((β + 1 : O) : WithTop O) = θ₁_α ∧ (ω : O) ^ β = β ∧ α < β)
  maxI_unbounded_imp_J_unbounded : ∀ {ξ β : O}, (ξ : WithTop O) < θ₂ →
    (β : WithTop O) < θ₁_α →
    (∀ σ ∈ I_α β, iota ξ σ ∈ JBar ξ) →
    ((β + 1 : O) : WithTop O) = θ₁_α →
    ((ξ + 1 : O) : WithTop O) = θ₂
  maxI_succ_mul_eq_κ : ∀ {γ : O}, ((α * (γ + 1) : O) : WithTop O) < θ₁_α →
    maxI (α * (γ + 1)) = κ_α (α * (γ + 1))
  maxI_strictMono : ∀ {β₁ β₂ : O}, (β₁ : WithTop O) < θ₁_α → (β₂ : WithTop O) < θ₁_α →
    β₁ < β₂ → maxI β₁ < maxI β₂
  dom_closed_limit : ∀ {η : O}, (((ω : O) ^ η : O) : WithTop O) < θ₂ → IsSuccLimit η →
    (∀ η' < η, ((α * η' : O) : WithTop O) < θ₁_α ∧
      (∀ σ, σ ≤ maxI (α * η') → iota ((ω : O) ^ η') σ ∈ JBar ((ω : O) ^ η'))) →
    ((α * η : O) : WithTop O) < θ₁_α ∧
    (∀ σ ∈ I_α (α * η), iota ((ω : O) ^ η) σ ∈ JBar ((ω : O) ^ η))
  /-- **Lemma 4.1** (proved in `2026-12-16-RnCarlsonPart2OrderReduction.lean`). -/
  lemma_4_1_mem : ∀ {η₁ η₂ : O}, η₁ < η₂ → (((ω : O) ^ η₂ : O) : WithTop O) < θ₂ →
    ∀ {δ₁ : O}, ν ((ω : O) ^ η₁ + 1) = ν ((ω : O) ^ η₁) + κ_α α * δ₁ →
      ν ((ω : O) ^ η₂) + κ_α α * δ₁ ∈ J ((ω : O) ^ η₂)
  /-- **Case 2 Claim 2** (derived from Lemmas 4.1, 4.3, 6.7, 2.2, 3.2(2)). -/
  case2_upper_excluded : ∀ {η' δ : O},
    (((ω : O) ^ (η' + 1) : O) : WithTop O) < θ₂ →
    ν ((ω : O) ^ η' + 1) = ν ((ω : O) ^ η') + κ_α α * (δ + 1) →
    ν ((ω : O) ^ (η' + 1)) + κ_α α * (δ + 1) + κ_α α ∉ J ((ω : O) ^ (η' + 1))
  /-- **Case 3 Claim 3** (derived from Lemmas 4.1, 4.3, 6.7, 2.2, 3.2(2)). -/
  case3_upper_excluded : ∀ {η δ γ : O},
    (((ω : O) ^ η : O) : WithTop O) < θ₂ → IsSuccLimit η → γ < α →
    maxI (α * η) = α * δ + γ →
    ν ((ω : O) ^ η) + κ_α α * δ + κ_α α ∉ J ((ω : O) ^ η)
  /-- **Case 3 Claim 4** (derived from Lemmas 4.1, 4.3, 6.7, 2.2, 3.2(2), 3.6(2)). -/
  case3_succ_mul_excluded : ∀ {η δ : O},
    (((ω : O) ^ η : O) : WithTop O) < θ₂ → IsSuccLimit η →
    maxI (α * η) = α * (δ + 1) →
    ν ((ω : O) ^ η) + κ_α α * (δ + 1) ∉ J ((ω : O) ^ η)
  dom_max_lt_add_alpha : ∀ {ξ a : O},
    ((ξ + 1 : O) : WithTop O) = θ₂ →
    ν ξ + κ_α α * a ∈ J ξ →
    ν ξ + κ_α α * a + κ_α α ∉ J ξ →
    ∃ γ < α, ∀ σ : O, iota ξ σ ∈ JBar ξ ↔ σ ≤ α * a + γ
  case3_mem_JBar : ∀ {η : O},
    (((ω : O) ^ η : O) : WithTop O) < θ₂ → IsSuccLimit η →
    ((α * η : O) : WithTop O) < θ₁_α →
    iota ((ω : O) ^ η) (maxI (α * η)) ∈ JBar ((ω : O) ^ η)
  succ_eq_of_mem_not_add : ∀ {ξ d : O},
    ((ξ + 1 : O) : WithTop O) < θ₂ →
    ν ξ + κ_α α * d ∈ JBar ξ →
    ν ξ + κ_α α * d + κ_α α ∉ J ξ →
    ν (ξ + 1) = ν ξ + κ_α α * (d + 1)
  succ_eq_of_mem_not_self : ∀ {ξ d : O},
    ((ξ + 1 : O) : WithTop O) < θ₂ →
    ν ξ + κ_α α * d ∈ JBar ξ →
    ν ξ + κ_α α * d ∉ J ξ →
    ν (ξ + 1) = ν ξ + κ_α α * d
  alpha_mul_lt_θ₁ : ∀ {η : O}, (((ω : O) ^ η : O) : WithTop O) < θ₂ →
    ((α * η : O) : WithTop O) < θ₁_α → ((α * (η + 1) : O) : WithTop O) < θ₁_α
  /-- In the bounded case of Case 3, `α + 1 < θ₁` whenever `ω^η + 1 = θ₂`. -/
  alpha_succ_lt_of_bounded : ∀ {η : O},
    (((ω : O) ^ η + 1 : O) : WithTop O) = θ₂ →
    ((α * η : O) : WithTop O) < θ₁_α →
    (maxI (α * η) ∈ I_α (α * η) ∧ ∀ x ∈ I_α (α * η), x ≤ maxI (α * η)) →
    ((α + 1 : O) : WithTop O) < θ₁
  /-- In the unbounded case of Case 3, `α + 1 = θ₁`. -/
  alpha_succ_eq_of_unbounded : ∀ {η : O},
    (((ω : O) ^ η + 1 : O) : WithTop O) = θ₂ →
    ((α * η + 1 : O) : WithTop O) = θ₁_α →
    (ω : O) ^ (α * η) = α * η →
    α < α * η →
    ((α + 1 : O) : WithTop O) = θ₁
  /-- In Case 2, Claim 2 rules out `ω^η + 1 = θ₂ ∧ α + 1 = θ₁`. -/
  unbounded_of_alpha_succ_eq : ∀ {ξ : O},
    ((ξ + 1 : O) : WithTop O) = θ₂ →
    ((α + 1 : O) : WithTop O) = θ₁ →
    ∀ x : O, ν ξ ≤ x → x ∈ J ξ

/-- If `ε` is an epsilon number (`ω^ε = ε`), then `ε` is closed under ordinal multiplication. -/
theorem epsilon_mul_lt {ε a b : O} (hε : (ω : O) ^ ε = ε) (ha : a < ε) (hb : b < ε) :
    a * b < ε := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul]
    rw [← hε]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero]
    rw [← hε]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hind : AddIndecomp ε := AddIndecomp.of_epsilon hε
  have h1_lt : (1 : O) < ε := by
    have h0 : (0 : O) < ε := hind.1
    by_contra hle; push Not at hle
    have : ε = 1 := le_antisymm hle (Order.one_le_iff_pos.2 h0)
    rw [this, opow_one] at hε
    exact (Ordinal.one_lt_omega0).ne hε.symm
  have hla : Ordinal.log ω a < ε :=
    (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 ha0).1 (hε.symm ▸ ha)
  have hlb : Ordinal.log ω b < ε :=
    (Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hb0).1 (hε.symm ▸ hb)
  have hsum : (Ordinal.log ω a + 1) + (Ordinal.log ω b + 1) < ε :=
    hind.2 (hind.2 hla h1_lt) (hind.2 hlb h1_lt)
  have ha_le : a < (ω : O) ^ (Ordinal.log ω a + 1) :=
    Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a
  have hb_le : b < (ω : O) ^ (Ordinal.log ω b + 1) :=
    Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 b
  calc a * b
      ≤ (ω : O) ^ (Ordinal.log ω a + 1) * (ω : O) ^ (Ordinal.log ω b + 1) :=
        mul_le_mul' ha_le.le hb_le.le
    _ = (ω : O) ^ ((Ordinal.log ω a + 1) + (Ordinal.log ω b + 1)) := (Ordinal.opow_add _ _ _).symm
    _ < (ω : O) ^ ε := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hsum
    _ = ε := hε

namespace Thm44Context

variable (C : Thm44Context)

theorem α_indecomp : AddIndecomp C.α := AddIndecomp.of_epsilon C.α_eps

theorem α_pos : 0 < C.α := C.α_indecomp.1

/-- The exact conclusion of **Theorem 4.4** (Carlson 2016, Part II, pp. 21–22) for a single `η`. -/
def Thm44Stmt (η : O) : Prop :=
  ∀ (lam : O) (n : ℕ), (ω : O) ∣ lam → η = lam + n →
    ((C.α * lam : O) : WithTop O) < C.θ₁_α ∧
    -- Part 1: ω^η + 1 < θ₂
    ((((ω : O) ^ η + 1 : O) : WithTop O) < C.θ₂ →
      (¬ IsSuccMul C.α (C.maxI (C.α * lam)) →
        ∀ σ : O, C.iota ((ω : O) ^ η) σ ∈ C.JBar ((ω : O) ^ η) ↔ σ ≤ C.maxI (C.α * (η + 1))) ∧
      (IsSuccMul C.α (C.maxI (C.α * lam)) →
        (∀ σ : O, C.iota ((ω : O) ^ η) σ ∈ C.JBar ((ω : O) ^ η) ↔ σ ≤ C.maxI (C.α * η)) ∧
        (0 < n → C.maxI (C.α * η) = C.κ_α (C.α * η)))) ∧
    -- Part 2: ω^η + 1 = θ₂ and α + 1 < θ₁
    ((((ω : O) ^ η + 1 : O) : WithTop O) = C.θ₂ → ((C.α + 1 : O) : WithTop O) < C.θ₁ →
      (¬ IsSuccMul C.α (C.maxI (C.α * lam)) →
        ∃ γ < C.α, ∀ σ : O, C.iota ((ω : O) ^ η) σ ∈ C.JBar ((ω : O) ^ η) ↔
          σ ≤ C.maxI (C.α * η + γ)) ∧
      (IsSuccMul C.α (C.maxI (C.α * lam)) →
        ∃ η' : O, η = η' + 1 ∧
          ∃ γ < C.α, ∀ σ : O, C.iota ((ω : O) ^ η) σ ∈ C.JBar ((ω : O) ^ η) ↔
            σ ≤ C.maxI (C.α * η' + γ))) ∧
    -- Part 3: ω^η + 1 = θ₂ and α + 1 = θ₁
    ((((ω : O) ^ η + 1 : O) : WithTop O) = C.θ₂ → ((C.α + 1 : O) : WithTop O) = C.θ₁ →
      ((η + 1 : O) : WithTop O) = C.θ₁_α)

/-- **Helper (p. 22):** If `ξ + 1 < θ₂`, `max(dom(ι_ξ))` is a successor multiple of `α`. -/
theorem thm_4_4_pred_succ_mul {ξ : O} (h : ((ξ + 1 : O) : WithTop O) < C.θ₂) :
    ∃ δ : O, C.ν (ξ + 1) = C.ν ξ + C.κ_α C.α * (δ + 1) ∧
      ∀ σ : O, C.iota ξ σ ∈ C.JBar ξ ↔ σ ≤ C.α * (δ + 1) := by
  obtain ⟨δ, hν⟩ := C.ν_succ_eq h
  exact ⟨δ, hν, C.dom_succ_mul_of_mem h hν⟩

/-- **Theorem 4.4, Case 1 (`η = 0`):**
Since `θ₂` is either `∞` or `θ + 1` with `ω ≤ θ`, we always have `ω^0 + 1 = 2 < θ₂`, so part
1(a) holds (`max(dom(ι_1)) = α = max(I_{α·1}^α)`). Parts 2 and 3 are vacuous.
(Note Carlson's p. 22 typo writing "2(a)" instead of "1(a)".) -/
theorem thm_4_4_case1 (h0_θ₁ : ((C.α * 0 : O) : WithTop O) < C.θ₁_α) :
    C.Thm44Stmt 0 := by
  intro lam n hlam hη
  have h2_lt : (((ω : O) ^ (0 : O) + 1 : O) : WithTop O) < C.θ₂ := by
    rw [opow_zero]
    rcases C.θ₂_inf_or_addIndec with hinf | ⟨θ, hθ, hωθ, _⟩
    · rw [hinf]; exact WithTop.coe_lt_top _
    · rw [hθ]
      have h2ω : (1 + 1 : O) < ω := by
        have : (1 + 1 : O) = (2 : ℕ) := by norm_num
        rw [this]; exact Ordinal.natCast_lt_omega0 2
      exact WithTop.coe_lt_coe.2 (lt_trans (lt_of_lt_of_le h2ω hωθ) (Order.lt_succ θ))
  have hlam0 : lam = 0 := le_antisymm (hη ▸ le_self_add) zero_le
  have hn0 : n = 0 := by
    have : (0 : O) = (n : O) := by simpa [hlam0] using hη
    exact_mod_cast this.symm
  subst hlam0; subst hn0
  refine ⟨h0_θ₁, fun _ => ⟨fun _ => ?_, fun hsm => ?_⟩,
    fun heq _ => (h2_lt.ne heq).elim,
    fun heq _ => (h2_lt.ne heq).elim⟩
  · have hν2 : C.ν (1 + 1) = C.ν 1 + C.κ_α C.α * 1 := by
      have h1 : C.ν 1 = C.κ_α C.α * (1 + 1 : O) := by simpa using C.ν_nat 1
      have h2 : C.ν (1 + 1) = C.κ_α C.α * (2 + 1 : O) := by
        have : (1 + 1 : O) = (2 : ℕ) := by norm_num
        rw [this]; exact C.ν_nat 2
      rw [h2, h1]
      have : (2 + 1 : O) = (1 + 1 : O) + 1 := by norm_num
      rw [this, mul_add, mul_one]
    have h2_lt' : ((1 + 1 : O) : WithTop O) < C.θ₂ := by simpa using h2_lt
    intro σ
    rw [opow_zero, zero_add, mul_one, C.I_α_self_max]
    simpa [mul_one] using C.dom_succ_mul_of_mem h2_lt' hν2 σ
  · rw [mul_zero, C.I_α_zero_max] at hsm
    exact (not_isSuccMul_zero C.α_pos hsm).elim

/-- **Theorem 4.4, Case 2 (`η = η' + 1`, successor case):**
Derives `Thm44Stmt (η' + 1)` from `Thm44Stmt η'`, `lemma_4_1_mem`, and `case2_upper_excluded`. -/
theorem thm_4_4_case2 {η' : O}
    (hη_lt : (((ω : O) ^ (η' + 1) : O) : WithTop O) < C.θ₂)
    (ih : C.Thm44Stmt η') :
    C.Thm44Stmt (η' + 1) := by
  intro lam n hlam hη
  have hη'_lt : (((ω : O) ^ η' : O) : WithTop O) < C.θ₂ :=
    lt_trans (WithTop.coe_lt_coe.2 ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ η'))) hη_lt
  have hη'_succ_lt : (((ω : O) ^ η' + 1 : O) : WithTop O) < C.θ₂ :=
    lt_of_le_of_lt
      (WithTop.coe_le_coe.2 (Order.add_one_le_of_lt ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ η'))))
      hη_lt
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp only [Nat.cast_zero, add_zero] at hη
    rcases hlam with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      by_contra hq0
      have : q = 0 := le_antisymm (not_lt.1 hq0) zero_le
      subst this
      rw [mul_zero] at hq
      rw [hq] at hη
      exact (lt_of_le_of_lt zero_le (Order.lt_succ η')).ne' hη
    have hlim : IsSuccLimit (η' + 1) := by
      rw [hη, hq]
      exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hq_pos
    exact Order.not_isSuccLimit_succ η' hlim
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn_pos)
  have hη'_eq : η' = lam + m := by
    have : η' + (1 : ℕ) = (lam + m) + (1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hη
    exact (Ordinal.add_right_cancel 1).1 this
  obtain ⟨hlam_θ₁, hih1, _, _⟩ := ih lam m hlam hη'_eq
  have hih1' := hih1 hη'_succ_lt
  obtain ⟨δ, hν_pred, hdom_pred⟩ := C.thm_4_4_pred_succ_mul hη'_succ_lt
  have hclaim1 : C.ν ((ω : O) ^ (η' + 1)) + C.κ_α C.α * (δ + 1) ∈ C.J ((ω : O) ^ (η' + 1)) :=
    C.lemma_4_1_mem (Order.lt_succ η') hη_lt hν_pred
  have hclaim2 : C.ν ((ω : O) ^ (η' + 1)) + C.κ_α C.α * (δ + 1) + C.κ_α C.α ∉ C.J ((ω : O) ^ (η' + 1)) :=
    C.case2_upper_excluded hη_lt hν_pred
  have hmax_le_iff : ∀ M : O,
      (∀ σ, C.iota ((ω : O) ^ η') σ ∈ C.JBar ((ω : O) ^ η') ↔ σ ≤ M) →
      C.α * (δ + 1) = M := fun M hM =>
    le_antisymm ((hM _).1 ((hdom_pred _).2 le_rfl)) ((hdom_pred _).1 ((hM _).2 le_rfl))
  have hαη'_θ₁ : ((C.α * (η' + 1) : O) : WithTop O) < C.θ₁_α := by
    have hstep : ∀ k : ℕ, k ≤ m → ((C.α * (lam + k) : O) : WithTop O) < C.θ₁_α := by
      intro k hk
      induction k with
      | zero => simpa using hlam_θ₁
      | succ k ihk =>
        have hkm : k < m := Nat.lt_of_succ_le hk
        have hle : lam + k ≤ η' := by
          rw [hη'_eq]
          exact add_le_add_right (Nat.cast_le.2 hkm.le) lam
        have hlt : (((ω : O) ^ (lam + k) : O) : WithTop O) < C.θ₂ :=
          lt_of_le_of_lt
            (WithTop.coe_le_coe.2 (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle))
            hη'_lt
        have heq_add : lam + ((k + 1 : ℕ) : O) = (lam + k) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, add_assoc]
        rw [heq_add]
        exact C.alpha_mul_lt_θ₁ hlt (ihk hkm.le)
    exact C.alpha_mul_lt_θ₁ hη'_lt (hη'_eq ▸ hstep m le_rfl)
  have hαη_succ_θ₁ : ((C.α * (η' + 1 + 1) : O) : WithTop O) < C.θ₁_α :=
    C.alpha_mul_lt_θ₁ hη_lt hαη'_θ₁
  refine ⟨hlam_θ₁, fun hsucc_lt => ⟨?_, ?_⟩, fun heq _ => ⟨?_, ?_⟩, fun heq hα1 => ?_⟩
  · -- Part 1(a)
    intro hnsm
    have hδ_eq : C.α * (δ + 1) = C.maxI (C.α * (η' + 1)) := hmax_le_iff _ (hih1'.1 hnsm)
    have hmem_bar : C.ν ((ω : O) ^ (η' + 1)) + C.κ_α C.α * (δ + 1) ∈ C.JBar ((ω : O) ^ (η' + 1)) := by
      have hm := (C.J_mem_succ_iff hsucc_lt).1 hclaim1
      exact (C.JBar_mem_succ_iff hsucc_lt).2 ⟨hm.1, hm.2.le⟩
    have hν_succ := C.succ_eq_of_mem_not_add hsucc_lt hmem_bar hclaim2
    have hdom := C.dom_succ_mul_of_mem hsucc_lt hν_succ
    intro σ
    rw [hdom, mul_add_one, hδ_eq,
      show C.α * (η' + 1 + 1) = C.α * (η' + 1) + C.α from mul_add_one C.α (η' + 1),
      C.maxI_add (by simpa [mul_add_one] using hαη_succ_θ₁), C.I_α_self_max]
  · -- Part 1(b)
    intro hsm
    have hδ_eq : C.α * (δ + 1) = C.maxI (C.α * η') := hmax_le_iff _ (hih1'.2 hsm).1
    have hmem_bar : C.ν ((ω : O) ^ (η' + 1)) + C.κ_α C.α * (δ + 1) ∈ C.JBar ((ω : O) ^ (η' + 1)) := by
      have hm := (C.J_mem_succ_iff hsucc_lt).1 hclaim1
      exact (C.JBar_mem_succ_iff hsucc_lt).2 ⟨hm.1, hm.2.le⟩
    have hν_succ := C.succ_eq_of_mem_not_add hsucc_lt hmem_bar hclaim2
    have hdom := C.dom_succ_mul_of_mem hsucc_lt hν_succ
    refine ⟨?_, ?_⟩
    · intro σ
      rw [hdom, mul_add_one, hδ_eq,
        show C.α * (η' + 1) = C.α * η' + C.α from mul_add_one C.α η',
        C.maxI_add (by simpa [mul_add_one] using hαη'_θ₁), C.I_α_self_max]
    · intro _
      exact C.maxI_succ_mul_eq_κ hαη'_θ₁
  · -- Part 2(a)
    intro hnsm
    have hδ_eq : C.α * (δ + 1) = C.maxI (C.α * (η' + 1)) := hmax_le_iff _ (hih1'.1 hnsm)
    obtain ⟨γ, hγ, hdom⟩ := C.dom_max_lt_add_alpha heq hclaim1 hclaim2
    have hlt_add : ((C.α * (η' + 1) + γ : O) : WithTop O) < C.θ₁_α :=
      lt_trans (WithTop.coe_lt_coe.2 (by
        rw [show C.α * (η' + 1 + 1) = C.α * (η' + 1) + C.α from mul_add_one C.α (η' + 1)]
        exact (add_lt_add_iff_left _).2 hγ)) hαη_succ_θ₁
    refine ⟨γ, hγ, fun σ => ?_⟩
    rw [hdom, hδ_eq, C.maxI_add hlt_add, C.maxI_of_lt_α hγ]
  · -- Part 2(b)
    intro hsm
    have hδ_eq : C.α * (δ + 1) = C.maxI (C.α * η') := hmax_le_iff _ (hih1'.2 hsm).1
    obtain ⟨γ, hγ, hdom⟩ := C.dom_max_lt_add_alpha heq hclaim1 hclaim2
    have hlt_add : ((C.α * η' + γ : O) : WithTop O) < C.θ₁_α :=
      lt_trans (WithTop.coe_lt_coe.2 (by
        rw [show C.α * (η' + 1) = C.α * η' + C.α from mul_add_one C.α η']
        exact (add_lt_add_iff_left _).2 hγ)) hαη'_θ₁
    refine ⟨η', rfl, γ, hγ, fun σ => ?_⟩
    rw [hdom, hδ_eq, C.maxI_add hlt_add, C.maxI_of_lt_α hγ]
  · -- Part 3 is vacuous because Claim 2 bounds J(ω^η).
    exact (hclaim2 (C.unbounded_of_alpha_succ_eq heq hα1 _ (le_self_add.trans le_self_add))).elim

/-- **Theorem 4.4, Case 3 (`η` a limit ordinal):**
Uses `dom_closed_limit` (from Lemma 4.2), `case3_mem_JBar` (Claims 1–2), `case3_upper_excluded`
(Claim 3), and `case3_succ_mul_excluded` (Claim 4). -/
theorem thm_4_4_case3 {η : O} (hlim : IsSuccLimit η)
    (hη_lt : (((ω : O) ^ η : O) : WithTop O) < C.θ₂)
    (ih : ∀ η' < η, C.Thm44Stmt η') :
    C.Thm44Stmt η := by
  intro lam n hlam hη
  have hn0 : n = 0 := by
    by_contra hne
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hη_succ : η = Order.succ (lam + m) := by
      rw [hη, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact Order.succ_eq_add_one (lam + m) |>.symm
    exact Order.not_isSuccLimit_succ (lam + m) (hη_succ ▸ hlim)
  subst hn0
  simp only [Nat.cast_zero, add_zero] at hη
  subst lam
  have hih_all : ∀ η' < η, ((C.α * η' : O) : WithTop O) < C.θ₁_α ∧
      (∀ σ, σ ≤ C.maxI (C.α * η') → C.iota ((ω : O) ^ η') σ ∈ C.JBar ((ω : O) ^ η')) := by
    intro η' hη'
    obtain ⟨lam', m', hlam', hη'_eq⟩ := exists_mul_omega_add_nat η'
    have hη'_lt : (((ω : O) ^ η' : O) : WithTop O) < C.θ₂ :=
      lt_trans (WithTop.coe_lt_coe.2 ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hη')) hη_lt
    have hη'_succ_lt : (((ω : O) ^ η' + 1 : O) : WithTop O) < C.θ₂ :=
      lt_of_le_of_lt
        (WithTop.coe_le_coe.2 (Order.add_one_le_of_lt ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hη')))
        hη_lt
    obtain ⟨hlam'_θ₁, h1', _, _⟩ := ih η' hη' lam' m' hlam' hη'_eq
    have h1'' := h1' hη'_succ_lt
    have hαη'_θ₁ : ((C.α * η' : O) : WithTop O) < C.θ₁_α := by
      have hstep : ∀ k : ℕ, k ≤ m' → ((C.α * (lam' + k) : O) : WithTop O) < C.θ₁_α := by
        intro k hk
        induction k with
        | zero => simpa using hlam'_θ₁
        | succ k ihk =>
          have hkm : k < m' := Nat.lt_of_succ_le hk
          have hkle : lam' + k < η := by
            refine lt_of_lt_of_le ?_ hη'.le
            rw [hη'_eq]
            exact (add_lt_add_iff_left lam').2 (Nat.cast_lt.2 hkm)
          have hlt : (((ω : O) ^ (lam' + k) : O) : WithTop O) < C.θ₂ :=
            lt_trans (WithTop.coe_lt_coe.2 ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hkle)) hη_lt
          have heq_add : lam' + ((k + 1 : ℕ) : O) = (lam' + k) + 1 := by
            rw [Nat.cast_add, Nat.cast_one, add_assoc]
          rw [heq_add]
          exact C.alpha_mul_lt_θ₁ hlt (ihk hkm.le)
      rw [hη'_eq]; exact hstep m' le_rfl
    refine ⟨hαη'_θ₁, fun σ hσ => ?_⟩
    by_cases hsm : IsSuccMul C.α (C.maxI (C.α * lam'))
    · exact ((h1''.2 hsm).1 σ).2 hσ
    · have hle : C.maxI (C.α * η') ≤ C.maxI (C.α * (η' + 1)) :=
        (C.maxI_strictMono hαη'_θ₁ (C.alpha_mul_lt_θ₁ hη'_lt hαη'_θ₁)
          (mul_lt_mul_of_pos_left (Order.lt_succ η') C.α_pos)).le
      exact ((h1''.1 hsm) σ).2 (hσ.trans hle)
  obtain ⟨hαη_θ₁, hI_sub_dom⟩ := C.dom_closed_limit hη_lt hlim hih_all
  rcases C.maxI_spec hαη_θ₁ with ⟨hmax_mem, hmax_ub⟩ | ⟨hθ₁_eq, hαη_eps, hα_lt_αη⟩
  · -- Bounded case: write maxI (α * η) = α * δ + γ with γ < α.
    set δ := C.maxI (C.α * η) / C.α
    set γ := C.maxI (C.α * η) % C.α
    have hγ : γ < C.α := Ordinal.mod_lt _ C.α_pos.ne'
    have hdecomp : C.maxI (C.α * η) = C.α * δ + γ := (Ordinal.div_add_mod _ C.α).symm
    have hclaim1 : C.iota ((ω : O) ^ η) (C.maxI (C.α * η)) ∈ C.JBar ((ω : O) ^ η) :=
      C.case3_mem_JBar hη_lt hlim hαη_θ₁
    have hclaim3 : C.ν ((ω : O) ^ η) + C.κ_α C.α * δ + C.κ_α C.α ∉ C.J ((ω : O) ^ η) :=
      C.case3_upper_excluded hη_lt hlim hγ hdecomp
    have hmem_δ : C.ν ((ω : O) ^ η) + C.κ_α C.α * δ ∈ C.JBar ((ω : O) ^ η) := by
      rw [← C.iota_mul]
      have hle : C.α * δ ≤ C.maxI (C.α * η) := hdecomp ▸ le_self_add
      have h0 : C.iota ((ω : O) ^ η) 0 = C.ν ((ω : O) ^ η) := by
        simpa using C.iota_mul ((ω : O) ^ η) 0
      rcases C.θ₂_inf_or_addIndec with hinf | ⟨θ, hθ, _, _⟩
      · have hsucc_lt : (((ω : O) ^ η + 1 : O) : WithTop O) < C.θ₂ := by
          rw [hinf]; exact WithTop.coe_lt_top _
        have h1 := (C.JBar_mem_succ_iff hsucc_lt).1 hclaim1
        exact (C.JBar_mem_succ_iff hsucc_lt).2
          ⟨h0 ▸ (C.iota_strictMono _).monotone zero_le,
           ((C.iota_strictMono _).monotone hle).trans h1.2⟩
      · rw [hθ] at hη_lt
        rcases lt_or_eq_of_le (Order.le_of_lt_add_one (WithTop.coe_lt_coe.1 hη_lt)) with hlt | heq
        · have hsucc_lt : (((ω : O) ^ η + 1 : O) : WithTop O) < C.θ₂ := by
            rw [hθ]; exact WithTop.coe_lt_coe.2 (Order.succ_lt_succ hlt)
          have h1 := (C.JBar_mem_succ_iff hsucc_lt).1 hclaim1
          exact (C.JBar_mem_succ_iff hsucc_lt).2
            ⟨h0 ▸ (C.iota_strictMono _).monotone zero_le,
             ((C.iota_strictMono _).monotone hle).trans h1.2⟩
        · have heq' : (((ω : O) ^ η + 1 : O) : WithTop O) = C.θ₂ := by rw [hθ, heq]
          rw [C.JBar_eq_J_of_top heq'] at hclaim1 ⊢
          exact C.J_downward heq' (h0 ▸ (C.iota_strictMono _).monotone zero_le)
            ((C.iota_strictMono _).monotone hle) hclaim1
    have hαη_succ_θ₁ : ((C.α * (η + 1) : O) : WithTop O) < C.θ₁_α :=
      C.alpha_mul_lt_θ₁ hη_lt hαη_θ₁
    refine ⟨hαη_θ₁, fun hsucc_lt => ⟨?_, ?_⟩, fun heq _ => ⟨?_, ?_⟩, fun heq hα1 => ?_⟩
    · -- Part 1(a)
      intro _
      have hν_succ := C.succ_eq_of_mem_not_add hsucc_lt hmem_δ hclaim3
      have hdom := C.dom_succ_mul_of_mem hsucc_lt hν_succ
      intro σ
      rw [hdom, mul_add_one,
        show C.α * (η + 1) = C.α * η + C.α from mul_add_one C.α η,
        C.maxI_add (by simpa [mul_add_one] using hαη_succ_θ₁),
        C.I_α_self_max, hdecomp, add_assoc]
      have hγα : γ + C.α = C.α := by
        have hsub : γ + (C.α - γ) = C.α := Ordinal.add_sub_cancel_of_le hγ.le
        have hsub_eq : C.α - γ = C.α := by
          apply le_antisymm (Ordinal.sub_le_self C.α γ)
          by_contra hlt; push Not at hlt
          exact (C.α_indecomp.2 hγ hlt).ne hsub
        rwa [hsub_eq] at hsub
      rw [hγα]
    · -- Part 1(b)
      intro hsm
      obtain ⟨hγ0, δ', hδ'⟩ := (isSuccMul_iff_of_add C.α_pos hγ).1 (hdecomp ▸ hsm)
      have hmax_eq : C.maxI (C.α * η) = C.α * (δ' + 1) := by
        rw [hdecomp, hγ0, add_zero, hδ']
      have hclaim4 := C.case3_succ_mul_excluded hη_lt hlim hmax_eq
      have hν_succ := C.succ_eq_of_mem_not_self hsucc_lt (hδ' ▸ hmem_δ) hclaim4
      have hdom := C.dom_succ_mul_of_mem hsucc_lt hν_succ
      refine ⟨fun σ => ?_, fun h => (Nat.lt_irrefl 0 h).elim⟩
      rw [hdom, hmax_eq]
    · -- Part 2(a)
      intro _
      have hmem_δ_J : C.ν ((ω : O) ^ η) + C.κ_α C.α * δ ∈ C.J ((ω : O) ^ η) := by
        rwa [← C.JBar_eq_J_of_top heq]
      obtain ⟨μ, hμ, hdom⟩ := C.dom_max_lt_add_alpha heq hmem_δ_J hclaim3
      have hγ_le_μ : γ ≤ μ := by
        have hle_max : C.α * δ + γ ≤ C.α * δ + μ :=
          (hdom (C.α * δ + γ)).1 (hdecomp ▸ hclaim1)
        exact (add_le_add_iff_left (C.α * δ)).1 hle_max
      let γ' : O := μ - γ
      have hγ' : γ' < C.α := lt_of_le_of_lt (Ordinal.sub_le_self μ γ) hμ
      have hγ_add : γ + γ' = μ := Ordinal.add_sub_cancel_of_le hγ_le_μ
      have hlt_add : ((C.α * η + γ' : O) : WithTop O) < C.θ₁_α :=
        lt_trans (WithTop.coe_lt_coe.2 (by
          rw [show C.α * (η + 1) = C.α * η + C.α from mul_add_one C.α η]
          exact (add_lt_add_iff_left _).2 hγ')) hαη_succ_θ₁
      refine ⟨γ', hγ', fun σ => ?_⟩
      rw [hdom, C.maxI_add hlt_add, C.maxI_of_lt_α hγ', hdecomp, add_assoc, hγ_add]
    · -- Part 2(b) is vacuous by Claim 4.
      intro hsm
      obtain ⟨hγ0, δ', hδ'⟩ := (isSuccMul_iff_of_add C.α_pos hγ).1 (hdecomp ▸ hsm)
      have hmax_eq : C.maxI (C.α * η) = C.α * (δ' + 1) := by
        rw [hdecomp, hγ0, add_zero, hδ']
      have hclaim4 := C.case3_succ_mul_excluded hη_lt hlim hmax_eq
      rw [C.JBar_eq_J_of_top heq] at hmem_δ
      exact (hclaim4 (hδ' ▸ hmem_δ)).elim
    · -- Part 3 is vacuous in the bounded case by `alpha_succ_lt_of_bounded`.
      exact ((C.alpha_succ_lt_of_bounded heq hαη_θ₁ ⟨hmax_mem, hmax_ub⟩).ne hα1).elim
  · -- Unbounded case: α * η is an epsilon number > α, so α * η = η and η + 1 = θ₁_α.
    have hαη_eq : C.α * η = η := by
      apply le_antisymm
      · by_contra hlt; push Not at hlt
        exact (epsilon_mul_lt hαη_eps hα_lt_αη hlt).ne rfl
      · exact le_mul_of_one_le_left zero_le (Order.one_le_iff_pos.2 C.α_pos)
    have htop : (((ω : O) ^ η + 1 : O) : WithTop O) = C.θ₂ :=
      C.maxI_unbounded_imp_J_unbounded hη_lt hαη_θ₁ hI_sub_dom hθ₁_eq
    have hα_eq : ((C.α + 1 : O) : WithTop O) = C.θ₁ :=
      C.alpha_succ_eq_of_unbounded htop hθ₁_eq hαη_eps hα_lt_αη
    refine ⟨hαη_θ₁, fun hsucc_lt => (htop.not_lt hsucc_lt).elim,
      fun _ hα_lt => (hα_lt.ne hα_eq).elim,
      fun _ _ => hαη_eq ▸ hθ₁_eq⟩

/-- **Theorem 4.4 (Second Recurrence Theorem for `≤₂`, Carlson 2016 Part II, p. 21):**
Proved by transfinite induction on `η` combining Cases 1, 2, and 3. -/
theorem thm_4_4 (h0_θ₁ : ((C.α * 0 : O) : WithTop O) < C.θ₁_α) :
    ∀ η : O, (((ω : O) ^ η : O) : WithTop O) < C.θ₂ → C.Thm44Stmt η := by
  intro η
  induction η using WellFoundedLT.induction with
  | ind η ih =>
    intro hη_lt
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨η', rfl⟩ | hlim
    · exact C.thm_4_4_case1 h0_θ₁
    · have hη'_lt : (((ω : O) ^ η' : O) : WithTop O) < C.θ₂ :=
        lt_trans (WithTop.coe_lt_coe.2 ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Order.lt_succ η'))) hη_lt
      exact C.thm_4_4_case2 hη_lt (ih η' (Order.lt_succ η') hη'_lt)
    · exact C.thm_4_4_case3 hlim hη_lt (fun η' hη' => ih η' hη'
        (lt_trans (WithTop.coe_lt_coe.2 ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hη')) hη_lt))

/-! ### 3. `R1Calculator` Corroboration Below `ε₀` (`by decide`) -/

private def oOne : ONote := .oadd 0 1 0
private def oTwo : ONote := .oadd 0 2 0
private def oOmega : ONote := .oadd oOne 1 0
private def oOmegaSq : ONote := .oadd oTwo 1 0

/-- Kernel-checked `R1Calculator` row-1 shadows below `ε₀` (`by decide`). -/
theorem r1check_sec4_shadows :
    R1Calculator.endpoint (0 : ONote) = 0 ∧
    R1Calculator.endpoint oOne = oOne ∧
    R1Calculator.endpoint oOmega = .oadd oOne 1 oOne ∧
    R1Calculator.endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 1 oOne, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨oOmega, by decide⟩ ⟨.oadd oOne 2 0, by decide⟩ = false ∧
    R1Calculator.intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true := by
  decide

end Thm44Context

end LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence

#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.AddIndecomp.of_epsilon
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.exists_mul_omega_add_nat
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.isSuccMul_iff_of_add
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.thm_4_4_pred_succ_mul
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.thm_4_4_case1
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.thm_4_4_case2
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.thm_4_4_case3
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.thm_4_4
#print axioms LogicUnity.CrossRepo.RnCarlsonPart2SecondRecurrence.Thm44Context.r1check_sec4_shadows
