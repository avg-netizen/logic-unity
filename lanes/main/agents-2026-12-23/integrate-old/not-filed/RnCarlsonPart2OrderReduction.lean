import LogicUnity.CrossRepo.RnCarlsonRecurrence
import R1Calculator.Correctness

/-!
# Carlson (2016) Structural Properties of `R₂`, Part II (§§3–4):
# Order Reduction Theorem & Second Recurrence Theorem for `≤₂`

Formalizes Timothy J. Carlson, *Structural Properties of `R₂`, Part II* (arXiv:1603.02107v1,
2016), §§3–4, with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Relativized Order-2 Context (`CarlsonPart2Context`)**:
   Exact axiomatization of Carlson's Part I + Part II §2 interface for an additively
   indecomposable ordinal `ρ` and an epsilon number `α > ρ`: `R_ρ`, `R_α`, `κ`, `I_γ`,
   `index`, `RTSI`, local incompressibility (Lemma 2.2), `≤₁`/`≤₂↓`/`≤₂↑` finite-set
   criteria, First Recurrence Theorem for `≤₂`, and Part I Lemma 8.6 / Theorem 8.8.
2. **§3 Definition 3.1 & All 9 Structural Observations**:
   Order-reduction map `ι_ξ (α * δ + γ) = ν_ξ + κ_α * δ + κ_γ` and retraction
   `ϕ_ξ (ν_ξ + κ_α * δ + χ) = α * δ + index χ`, proving all 9 observations of §3
   (divisibility, continuity, weak monotonicity, left-inverse, least preimage, closure).
3. **§3 Lemma 3.2 (Parts 1, 2, 3)**:
   - Part 1 (`lemma_3_2_part1`): lifting an `α`-covering `g : ϕ_ξ[Z] → λ` to a `ρ`-covering
     `g' : Z → ι_ξ(λ)` embedding into `R_{κ_α}`.
   - Part 2 (`lemma_3_2_part2`): descending a `ρ`-covering `h : Z* → J` on a locally
     incompressible `Z* ⊇ ι_ξ[Z]` to an `α`-covering `h' : Z → [0, λ]`.
   - Part 3 (`lemma_3_2_part3`): `λ' ≤^α_1 λ + 1 ↔ λ + 1 ∈ dom(ι_ξ) ∧ ι_ξ(λ') ≤^ρ_1 ι_ξ(λ + 1)`.
4. **§3 Theorem 3.3 (Order Reduction Theorem) & Chain-Length Reduction Corollary**:
   - `order_reduction_theorem`: for `ξ < θ₂`, `1 ≤ λ' < λ ∈ dom(ι_ξ)`, `k ∈ {1, 2}`,
     `λ' ≤^α_k λ ↔ ι_ξ(λ') ≤^ρ_k ι_ξ(λ)`.
   - `order_reduction_chain_length`: reduces `≤^ρ_2`-chain length in `J_ξ` by 1 into `R_α`.
5. **§4 Lemmas 4.1, 4.2, 4.3 & Theorem 4.4 (Second Recurrence Theorem for `≤₂`)**:
   - `lemma_4_1`: `J_{ω^η₁}` is `ρ`-isomorphic to a proper initial segment of `J_{ω^η₂}`.
   - `lemma_4_2`: `dom(ι_{ω^η'}) ⊆ dom(ι_{ω^η})` for `η' < η`.
   - `lemma_4_3`: `ρ`-covering reflection from `[ν_ξ, ν)` into some `J_{ω^η}` (`ω^η < ξ`).
   - `second_recurrence_row2`: full Theorem 4.4 (Parts 1a, 1b, 2a, 2b, 3) by transfinite
     induction on `η` (zero, successor, limit).
6. **Pure-`R₂` (`ρ = 1`) Unconditional Instantiations & `R1Calculator` Checks below `ε₀`**:
   Connects directly to `RnCarlsonRecurrence` for pure `R₂` (`presents (· ≤ 2) false rows`)
   and verifies `< ε₀` component lengths via `R1Calculator` (`by decide`).
-/

namespace LogicUnity.CrossRepo.RnCarlsonPart2OrderReduction

open Classical Ordinal
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 0. Additively indecomposable ordinals and ordinal division helpers -/

section AddIndecomp

/-- An ordinal `σ` is additively indecomposable (principal for `+` and positive):
`0 < σ` and `a < σ → b < σ → a + b < σ`. -/
def AddIndecomp (σ : O) : Prop :=
  0 < σ ∧ ∀ a < σ, ∀ b < σ, a + b < σ

theorem AddIndecomp.pos {σ : O} (h : AddIndecomp σ) : 0 < σ := h.1

theorem AddIndecomp.ne_zero {σ : O} (h : AddIndecomp σ) : σ ≠ 0 := ne_of_gt h.1

theorem AddIndecomp.add_lt {σ a b : O} (h : AddIndecomp σ) (ha : a < σ) (hb : b < σ) :
    a + b < σ := h.2 a ha b hb

theorem AddIndecomp.isPrincipal {σ : O} (h : AddIndecomp σ) : IsPrincipal (· + ·) σ :=
  fun _ _ ha hb => h.2 _ ha _ hb

theorem AddIndecomp.add_eq_right {σ a : O} (h : AddIndecomp σ) (ha : a < σ) :
    a + σ = σ :=
  (Ordinal.isPrincipal_add_iff_add_left_eq_self.1 h.isPrincipal) a ha

theorem AddIndecomp.mul_add_eq_mul_succ {σ δ γ : O} (h : AddIndecomp σ) (hγ : γ < σ) :
    σ * δ + γ + σ = σ * (δ + 1) := by
  rw [add_assoc, h.add_eq_right hγ, mul_add_one]

theorem AddIndecomp.add_lt_mul_of_lt {σ δ₁ δ₂ γ : O} (_ : AddIndecomp σ)
    (hδ : δ₁ < δ₂) (hγ : γ < σ) : σ * δ₁ + γ < σ * δ₂ := by
  have h1 : σ * δ₁ + γ < σ * δ₁ + σ := (Ordinal.isNormal_add_right (σ * δ₁)).strictMono hγ
  have h2 : σ * δ₁ + σ ≤ σ * δ₂ := by
    rw [← mul_add_one]
    exact mul_le_mul_right (Order.add_one_le_of_lt hδ) σ
  exact h1.trans_le h2

theorem mul_add_div_eq {σ δ γ : O} (hσ : 0 < σ) (hγ : γ < σ) :
    (σ * δ + γ) / σ = δ := by
  apply le_antisymm
  · rw [← Order.lt_add_one_iff, ← Ordinal.lt_mul_iff_div_lt hσ.ne', mul_add_one]
    exact (Ordinal.isNormal_add_right (σ * δ)).strictMono hγ
  · rw [← Ordinal.mul_le_iff_le_div hσ.ne']
    exact le_self_add

theorem mul_add_mod_eq {σ δ γ : O} (hσ : 0 < σ) (hγ : γ < σ) :
    (σ * δ + γ) % σ = γ := by
  have h := Ordinal.div_add_mod (σ * δ + γ) σ
  rw [mul_add_div_eq hσ hγ] at h
  exact (add_right_inj (σ * δ)).1 h

theorem mul_add_injective {σ δ₁ δ₂ γ₁ γ₂ : O} (hσ : 0 < σ)
    (hγ₁ : γ₁ < σ) (hγ₂ : γ₂ < σ) (heq : σ * δ₁ + γ₁ = σ * δ₂ + γ₂) :
    δ₁ = δ₂ ∧ γ₁ = γ₂ := by
  have hδ : δ₁ = δ₂ := by
    have := congrArg (· / σ) heq
    rwa [mul_add_div_eq hσ hγ₁, mul_add_div_eq hσ hγ₂] at this
  subst hδ
  exact ⟨rfl, (add_right_inj (σ * δ₁)).1 heq⟩

theorem mul_add_lt_iff {σ δ₁ δ₂ γ₁ γ₂ : O}
    (hγ₁ : γ₁ < σ) (hγ₂ : γ₂ < σ) :
    σ * δ₁ + γ₁ < σ * δ₂ + γ₂ ↔ δ₁ < δ₂ ∨ (δ₁ = δ₂ ∧ γ₁ < γ₂) := by
  constructor
  · intro hlt
    rcases lt_trichotomy δ₁ δ₂ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, (Ordinal.isNormal_add_right (σ * δ₁)).strictMono.lt_iff_lt.1 hlt⟩
    · exfalso
      have h1 : σ * δ₂ + γ₂ < σ * δ₂ + σ := (Ordinal.isNormal_add_right (σ * δ₂)).strictMono hγ₂
      have h2 : σ * δ₂ + σ ≤ σ * δ₁ := by
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt h) σ
      exact (hlt.trans (h1.trans_le (h2.trans le_self_add))).false
  · rintro (h | ⟨rfl, h⟩)
    · have h1 : σ * δ₁ + γ₁ < σ * δ₁ + σ := (Ordinal.isNormal_add_right (σ * δ₁)).strictMono hγ₁
      have h2 : σ * δ₁ + σ ≤ σ * δ₂ := by
        rw [← mul_add_one]
        exact mul_le_mul_right (Order.add_one_le_of_lt h) σ
      exact h1.trans_le (h2.trans le_self_add)
    · exact (Ordinal.isNormal_add_right (σ * δ₁)).strictMono h

theorem dvd_iff_mod_eq_zero {σ x : O} :
    σ ∣ x ↔ x % σ = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp
  · intro h
    refine ⟨x / σ, ?_⟩
    have := Ordinal.div_add_mod x σ
    rw [h, add_zero] at this
    exact this.symm

theorem mul_div_le_self (σ x : O) : σ * (x / σ) ≤ x := by
  have h := Ordinal.div_add_mod x σ
  calc σ * (x / σ) ≤ σ * (x / σ) + x % σ := le_self_add
    _ = x := h

theorem add_dvd_of_dvd {σ a b : O} (ha : σ ∣ a) (hb : σ ∣ b) : σ ∣ a + b := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  exact ⟨q₁ + q₂, (mul_add σ q₁ q₂).symm⟩

theorem sub_dvd_of_dvd {σ a b : O} (ha : σ ∣ a) (hb : σ ∣ b) : σ ∣ b - a := by
  rcases ha with ⟨q₁, rfl⟩
  rcases hb with ⟨q₂, rfl⟩
  refine ⟨q₂ - q₁, ?_⟩
  rcases le_or_gt q₁ q₂ with h | h
  · have hsum : σ * q₁ + σ * (q₂ - q₁) = σ * q₂ := by
      rw [← mul_add, Ordinal.add_sub_cancel_of_le h]
    exact Ordinal.sub_eq_of_add_eq hsum
  · have hle : σ * q₂ ≤ σ * q₁ := mul_le_mul_right h.le σ
    rw [Ordinal.sub_eq_zero_iff_le.2 hle, Ordinal.sub_eq_zero_iff_le.2 h.le, mul_zero]

theorem AddIndecomp.of_epsilon {α : O} (hα : (ω : O) ^ α = α) : AddIndecomp α :=
  ⟨by rw [← hα]; exact opow_pos α omega0_pos,
   fun _ ha _ hb => (hα ▸ isPrincipal_add_omega0_opow α) ha hb⟩

end AddIndecomp

/-! ### 1. Relativized order-2 structures, coverings, and Carlson's Part I / §2 interface -/

section Context

/-- A set `X` of ordinals is `σ`-closed (in Carlson's sense, not topologically closed)
if whenever `x ∈ X`, its largest `σ`-multiple `σ * (x / σ)` also belongs to `X`. -/
def IsClosed (σ : O) (X : Set O) : Prop :=
  ∀ x ∈ X, σ * (x / σ) ∈ X

theorem IsClosed.union {σ : O} {X Y : Set O} (hX : IsClosed σ X) (hY : IsClosed σ Y) :
    IsClosed σ (X ∪ Y) := fun x hx =>
  hx.elim (fun h => Or.inl (hX x h)) (fun h => Or.inr (hY x h))

theorem IsClosed.of_dvd {σ : O} {X : Set O} (hσ : 0 < σ) (h : ∀ x ∈ X, σ ∣ x) :
    IsClosed σ X := by
  intro x hx
  rcases h x hx with ⟨q, rfl⟩
  have h0 : σ * q / σ = q := by simpa using mul_add_div_eq hσ hσ
  rw [h0]; exact hx

/-- A map `h` is a `σ`-embedding of `X` into `R_σ` (Carlson Part I Lemma 2.4):
strictly increasing on `X`, preserves `σ`-divisibility, and preserves remainders `< σ`. -/
def IsEmbed (σ : O) (X : Set O) (h : O → O) : Prop :=
  StrictMonoOn h X ∧
  (∀ x ∈ X, σ ∣ x → σ ∣ h x) ∧
  (∀ q r, r < σ → σ * q + r ∈ X → σ * q ∈ X → h (σ * q + r) = h (σ * q) + r)

/-- A map `h` is a covering of `X` for an order-2 relation family `le` (`k ∈ {1, 2}`):
strictly increasing on `X` and preserves `le 1` and `le 2` on `X`. -/
def IsCovering (le : ℕ → O → O → Prop) (σ : O) (X : Set O) (h : O → O) : Prop :=
  IsEmbed σ X h ∧
  (∀ k, k = 1 ∨ k = 2 → ∀ x ∈ X, ∀ y ∈ X, le k x y → le k (h x) (h y))

theorem IsCovering.strictMonoOn {le : ℕ → O → O → Prop} {σ : O} {X : Set O} {h : O → O}
    (hc : IsCovering le σ X h) : StrictMonoOn h X := hc.1.1

theorem IsCovering.mono {le : ℕ → O → O → Prop} {σ : O} {X Y : Set O} {h : O → O}
    (hc : IsCovering le σ X h) (hYX : Y ⊆ X) : IsCovering le σ Y h :=
  ⟨⟨hc.1.1.mono hYX, fun x hx => hc.1.2.1 x (hYX hx),
    fun q r hr h1 h2 => hc.1.2.2 q r hr (hYX h1) (hYX h2)⟩,
   fun k hk x hx y hy => hc.2 k hk x (hYX hx) y (hYX hy)⟩

theorem IsCovering.comp {le : ℕ → O → O → Prop} {σ : O} {X Y : Set O} {h₁ h₂ : O → O}
    (hc₁ : IsCovering le σ X h₁) (hmap : Set.MapsTo h₁ X Y)
    (hc₂ : IsCovering le σ Y h₂) : IsCovering le σ X (h₂ ∘ h₁) := by
  refine ⟨⟨hc₂.1.1.comp hc₁.1.1 hmap, ?_, ?_⟩, ?_⟩
  · intro x hx hdvd
    exact hc₂.1.2.1 (h₁ x) (hmap hx) (hc₁.1.2.1 x hx hdvd)
  · intro q r hr hqr hq
    have hdvd : σ ∣ h₁ (σ * q) := hc₁.1.2.1 (σ * q) hq (dvd_mul_right σ q)
    rcases hdvd with ⟨q', hq'⟩
    have h1eq : h₁ (σ * q + r) = σ * q' + r := by
      rw [hc₁.1.2.2 q r hr hqr hq, hq']
    have hq'mem : σ * q' ∈ Y := hq' ▸ hmap hq
    have hq'rmem : σ * q' + r ∈ Y := h1eq ▸ hmap hqr
    simp only [Function.comp_apply, h1eq]
    rw [hc₂.1.2.2 q' r hr hq'rmem hq'mem, ← hq']
  · intro k hk x hx y hy hxy
    exact hc₂.2 k hk (h₁ x) (hmap hx) (h₁ y) (hmap hy) (hc₁.2 k hk x hx y hy hxy)

/-- An isomorphism between `X` and `Y` as substructures of `(Ord; ≤, le 1, le 2)`. -/
def IsIso (le : ℕ → O → O → Prop) (σ : O) (X Y : Set O) (h : O → O) : Prop :=
  Set.BijOn h X Y ∧ IsCovering le σ X h ∧
  (∀ k, k = 1 ∨ k = 2 → ∀ x ∈ X, ∀ y ∈ X, le k (h x) (h y) → le k x y)

/-- Carlson (2016) Part II context: fixes an additively indecomposable `ρ`, an epsilon
number `α > ρ`, the two relativized order-2 structures `R_ρ` (`leR`) and `R_α` (`leA`),
the `κ`-enumeration below `κ α` with `index`, the `≤^ρ_2`-component family `(ν_ξ, J_ξ, J̄_ξ)`
for `ξ < θ₂`, and the `R_α` `≤^α_1`-component family `(κ^α_β, I^α_β)` for `β < θ₁^α`,
together with the exact Part I + Part II §2 theorems cited in Carlson's proofs of §§3–4. -/
structure CarlsonPart2Context where
  /-- Base additively indecomposable ordinal `ρ`. -/
  ρ : O
  ρ_indecomp : AddIndecomp ρ
  /-- Epsilon number `α > ρ`. -/
  α : O
  α_eps : (ω : O) ^ α = α
  ρ_lt_α : ρ < α
  ρ_dvd_α : ρ ∣ α
  /-- Order-2 relations `≤^ρ_k` (`k = 1, 2`) on `R_ρ`. -/
  leR : ℕ → O → O → Prop
  /-- Order-2 relations `≤^α_k` (`k = 1, 2`) on `R_α`. -/
  leA : ℕ → O → O → Prop
  /-- Basic order-2 axioms for `leR`. -/
  leR_refl : ∀ k, k = 1 ∨ k = 2 → ∀ x, leR k x x
  leR_trans : ∀ k, k = 1 ∨ k = 2 → ∀ {x y z}, leR k x y → leR k y z → leR k x z
  leR_le : ∀ k, k = 1 ∨ k = 2 → ∀ {x y}, leR k x y → x ≤ y
  leR_two_to_one : ∀ {x y}, leR 2 x y → leR 1 x y
  leR_between_one : ∀ {x y z}, x ≤ y → y ≤ z → leR 1 x z → leR 1 x y
  leR_between_two : ∀ {x y z}, leR 2 x z → leR 1 x y → leR 1 y z → leR 2 x y
  /-- Basic order-2 axioms for `leA`. -/
  leA_refl : ∀ k, k = 1 ∨ k = 2 → ∀ x, leA k x x
  leA_trans : ∀ k, k = 1 ∨ k = 2 → ∀ {x y z}, leA k x y → leA k y z → leA k x z
  leA_le : ∀ k, k = 1 ∨ k = 2 → ∀ {x y}, leA k x y → x ≤ y
  leA_two_to_one : ∀ {x y}, leA 2 x y → leA 1 x y
  leA_between_one : ∀ {x y z}, x ≤ y → y ≤ z → leA 1 x z → leA 1 x y
  /-- Limit continuity of `≤_1` (Part I Lemma 3.8(2)). -/
  leR_one_limit : ∀ {x y}, IsSuccLimit y → x < y → (∀ z, x ≤ z → z < y → leR 1 x z) → leR 1 x y
  leA_one_limit : ∀ {x y}, IsSuccLimit y → x < y → (∀ z, x ≤ z → z < y → leA 1 x z) → leA 1 x y
  /-- `κ`-enumeration in `R_ρ` up to `α`. -/
  κ : O → O
  κ_zero : κ 0 = 0
  κ_strictMono : StrictMono κ
  κ_isNormal : IsNormal κ
  κ_not_leR1 : ∀ {γ₁ γ₂ : O}, γ₁ < γ₂ → γ₂ < α → ¬ leR 1 (κ γ₁) (κ γ₂)
  κα_indecomp : AddIndecomp (κ α)
  ρ_dvd_κα : ρ ∣ κ α
  /-- `index` on `[0, κ α)` (Part I). -/
  index : O → O
  index_κ : ∀ γ < α, index (κ γ) = γ
  index_lt : ∀ χ < κ α, index χ < α
  index_mono : ∀ {χ₁ χ₂}, χ₁ ≤ χ₂ → χ₂ < κ α → index χ₁ ≤ index χ₂
  κ_index_le : ∀ χ < κ α, κ (index χ) ≤ χ
  κ_index_leR1 : ∀ χ < κ α, leR 1 (κ (index χ)) χ
  index_eq_zero_iff : ∀ χ < κ α, index χ = 0 → χ = 0
  /-- Recurrence Theorem for Small Intervals (RTSI, Part I Theorem 8.1) at `κ α`. -/
  rtsi_shift : ∀ (δ χ₁ χ₂ : O) (k : ℕ), k = 1 ∨ k = 2 →
    0 < χ₁ → χ₁ ≤ χ₂ → χ₂ < κ α →
    (leR k (κ α * δ + χ₁) (κ α * δ + χ₂) ↔ leR k χ₁ χ₂)
  rtsi_no_leR2_into_small : ∀ (δ u χ : O), u ≤ κ α * δ → 0 < χ → χ < κ α →
    ¬ leR 2 u (κ α * δ + χ)
  rtsi_no_leR1_across_block : ∀ (δ χ : O), 0 < χ → χ < κ α →
    ¬ leR 1 (κ α * δ + χ) (κ α * (δ + 1))
  rtsi_small_to_mul_false : ∀ (δ₁ δ₂ χ : O) (k : ℕ), k = 1 ∨ k = 2 →
    0 < χ → χ < κ α → κ α * δ₁ + χ < κ α * δ₂ → ¬ leR k (κ α * δ₁ + χ) (κ α * δ₂)
  rtsi_no_cross_small : ∀ (δ₁ δ₂ χ₁ χ₂ : O) (k : ℕ), k = 1 ∨ k = 2 →
    δ₁ < δ₂ → 0 < χ₁ → χ₁ < κ α → χ₂ < κ α →
    ¬ leR k (κ α * δ₁ + χ₁) (κ α * δ₂ + χ₂)
  rtsi_mul_to_small : ∀ (δ₁ δ₂ χ : O), δ₁ ≤ δ₂ → 0 < χ → χ < κ α →
    (leR 1 (κ α * δ₁) (κ α * δ₂ + χ) ↔ leR 1 (κ α * δ₁) (κ α * δ₂ + κ (index χ)))
  /-- Same divisibility rules for `leR` at `ρ` and `leA` at `α` (Part I Lemma 3.1 & RTSI). -/
  leR_div_left : ∀ {x y}, x < y → leR 1 x y → ρ ∣ x
  leA_div_left : ∀ {x y}, x < y → leA 1 x y → α ∣ x
  leA_two_limit_mul : ∀ {x y}, x < y → leA 2 x y →
    (∃ q, IsSuccLimit q ∧ x = α * q) ∧ (∃ q, IsSuccLimit q ∧ y = α * q)
  leA_one_limit_mul : ∀ {x y}, x < y → leA 1 x (y + 1) →
    ∃ q, IsSuccLimit q ∧ x = α * q
  /-- `θ₂` (either `⊤` or `↑(θ + 1)` with `θ` infinite additively indecomposable, Part I Thm 8.8),
  `θ₁`, and the `≤^ρ_2`-component family `ν_ξ`, `J_ξ`, `J̄_ξ` (Part I Lemma 8.6). -/
  θ₂ : WithTop O
  θ₂_shape : θ₂ = ⊤ ∨ ∃ θ : O, ω ≤ θ ∧ AddIndecomp θ ∧ θ₂ = ↑(θ + 1)
  α_succ_eq_θ₁ : Prop
  ν : O → O
  ν_dvd : ∀ ξ : O, (ξ : WithTop O) < θ₂ → κ α ∣ ν ξ
  ν_strictMono : ∀ {ξ₁ ξ₂ : O}, (ξ₁ : WithTop O) < θ₂ → (ξ₂ : WithTop O) < θ₂ →
    ξ₁ < ξ₂ → ν ξ₁ < ν ξ₂
  ν_nat : ∀ m : ℕ, ((m : O) : WithTop O) < θ₂ → ν (m : O) = κ α * ((m : O) + 1)
  ν_succ_mul : ∀ ξ : O, ((ξ + 1 : O) : WithTop O) < θ₂ →
    ∃ d : O, ν (ξ + 1) = ν ξ + κ α * (d + 1)
  ν_limit_sup : ∀ {ξ x : O}, (ξ : WithTop O) < θ₂ → IsSuccLimit ξ → x < ν ξ →
    ∃ ξ' < ξ, x < ν ξ'
  ν_leR1_mono : ∀ {ξ₁ ξ₂ : O}, (ξ₂ : WithTop O) < θ₂ → ξ₁ ≤ ξ₂ → leR 1 (ν ξ₁) (ν ξ₂)
  ν_leR2_isLimit : ∀ {ξ ν' : O}, (ξ : WithTop O) < θ₂ → ν ξ < ν' → leR 2 (ν ξ) ν' →
    IsSuccLimit ξ
  leR2_limit_of_mid : ∀ {x μ y : O}, x < μ → μ < y → leR 2 x y → leR 2 μ y →
    ∀ z < y, ∃ u, z < u ∧ u < y ∧ leR 2 x u
  inJ : O → O → Prop
  inJbar : O → O → Prop
  inJ_to_bar : ∀ {ξ x}, inJ ξ x → inJbar ξ x
  inJbar_ge : ∀ {ξ x}, inJbar ξ x → ν ξ ≤ x
  inJbar_self : ∀ {ξ : O}, (ξ : WithTop O) < θ₂ → inJbar ξ (ν ξ)
  inJ_self : ∀ {ξ : O}, (ξ : WithTop O) < θ₂ → inJ ξ (ν ξ)
  inJ_down : ∀ {ξ x y}, inJ ξ y → ν ξ ≤ x → x ≤ y → inJ ξ x
  inJbar_down : ∀ {ξ x y}, inJbar ξ y → ν ξ ≤ x → x ≤ y → inJbar ξ x
  inJ_of_succ_lt : ∀ {ξ x : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    (inJ ξ x ↔ ν ξ ≤ x ∧ x < ν (ξ + 1))
  inJbar_of_succ_lt : ∀ {ξ x : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    (inJbar ξ x ↔ ν ξ ≤ x ∧ x ≤ ν (ξ + 1))
  inJ_eq_bar_of_top : ∀ {ξ x : O}, ((ξ + 1 : O) : WithTop O) = θ₂ →
    (inJ ξ x ↔ inJbar ξ x)
  inJbar_of_leR1_top : ∀ {ξ x y : O}, ((ξ + 1 : O) : WithTop O) = θ₂ →
    inJbar ξ x → leR 1 x y → inJbar ξ y
  /-- Part I Lemma 8.6(4, 9, 10, 11, 13, 14) on `J_ξ` and `J̄_ξ`. -/
  ν_leR1_Jbar : ∀ {ξ x : O}, (ξ : WithTop O) < θ₂ → inJbar ξ x → leR 1 (ν ξ) x
  ν_leR2_iff_dvd : ∀ {ξ x : O}, (ξ : WithTop O) < θ₂ → inJ ξ x →
    (leR 2 (ν ξ) x ↔ κ α ∣ x)
  ν_not_leR2_succ : ∀ {ξ : O}, ((ξ + 1 : O) : WithTop O) < θ₂ → ¬ leR 2 (ν ξ) (ν (ξ + 1))
  Jbar_block_closure : ∀ {ξ δ γ : O}, (ξ : WithTop O) < θ₂ → γ < α →
    inJbar ξ (ν ξ + κ α * δ + κ γ) →
    ∀ χ < κ (γ + 1), inJbar ξ (ν ξ + κ α * δ + χ)
  J_block_closure : ∀ {ξ δ γ : O}, (ξ : WithTop O) < θ₂ → γ < α →
    inJ ξ (ν ξ + κ α * δ + κ γ) →
    ∀ χ < κ (γ + 1), inJ ξ (ν ξ + κ α * δ + χ)
  leR2_Jbar_lower_bound : ∀ {ξ x y : O}, (ξ : WithTop O) < θ₂ →
    inJbar ξ y → leR 2 x y → x < ν ξ → False
  J_unbounded_iff : ∀ {ξ : O}, (ξ : WithTop O) < θ₂ →
    ((∀ x, ν ξ ≤ x → inJ ξ x) ↔ α_succ_eq_θ₁ ∧ ((ξ + 1 : O) : WithTop O) = θ₂)
  J_bounded_has_max : ∀ {ξ : O}, (ξ : WithTop O) < θ₂ →
    (¬ ∀ x, ν ξ ≤ x → inJ ξ x) →
    ∃ m, inJbar ξ m ∧ ∀ x, inJbar ξ x → x ≤ m
  /-- Local incompressibility (Part II §2, Definition 2.1 & Lemma 2.2) & `α`-incompressibility. -/
  LocIncomp : Set O → Prop
  LocIncomp_union : ∀ {X Y}, LocIncomp X → LocIncomp Y → LocIncomp (X ∪ Y)
  LocIncomp_of_dvd : ∀ {X}, (∀ x ∈ X, κ α ∣ x) → LocIncomp X
  LocIncomp_cover_ge : ∀ {X : Set O} {h : O → O},
    LocIncomp X → IsCovering leR ρ X h →
    (∀ μ ∈ X, κ α ∣ μ → κ α ∣ h μ) →
    ∀ μ χ, κ α ∣ μ → χ < κ α → μ + χ ∈ X → μ ∈ X →
      h μ + κ (index χ) ≤ h (μ + χ)
  LocIncomp_exists_in_interval : ∀ {μ₁ μ₂ γ : O} {X : Set O},
    X.Finite → κ α ∣ μ₁ → κ α ∣ μ₂ → μ₁ ≤ μ₂ → γ < α →
    (∀ x ∈ X, μ₁ ≤ x ∧ x < μ₂ + κ γ) →
    ∃ X' : Set O, X'.Finite ∧ LocIncomp X' ∧ X ⊆ X' ∧
      (∀ x ∈ X', μ₁ ≤ x ∧ x < μ₂ + κ γ)
  IncompA : Set O → Prop
  IncompA_closed : ∀ {Z}, IncompA Z → IsClosed α Z
  IncompA_finite : ∀ {Z}, IncompA Z → Z.Finite
  IncompA_exists : ∀ (m : O), ∃ Z : Set O, IncompA Z ∧ m ∈ Z ∧ ∀ x ∈ Z, x ≤ m
  IncompA_no_shrink : ∀ {Z : Set O} {m : O} {h : O → O},
    IncompA Z → m ∈ Z → (∀ x ∈ Z, x ≤ m) →
    IsCovering leA α Z h → m ≤ h m
  /-- Finite-set covering criteria for `≤^ρ_1`, `≤^ρ_2`, `≤^α_1`, `≤^α_2`
  (Part I Lemmas 3.4, 3.6, 3.9, 3.10). -/
  leR1_iff_cover : ∀ {a b : O}, a < b →
    (leR 1 a b ↔ ∀ (X Y : Set O), X.Finite → Y.Finite →
      IsClosed ρ X → IsClosed ρ Y →
      (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
      ∃ h : O → O, IsCovering leR ρ (X ∪ Y) h ∧
        (∀ x ∈ X, h x = x) ∧ (∀ y ∈ Y, h y < a))
  leA1_iff_cover : ∀ {a b : O}, a < b →
    (leA 1 a b ↔ ∀ (X Y : Set O), X.Finite → Y.Finite →
      IsClosed α X → IsClosed α Y →
      (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
      ∃ h : O → O, IsCovering leA α (X ∪ Y) h ∧
        (∀ x ∈ X, h x = x) ∧ (∀ y ∈ Y, h y < a))
  /-- Downward (`≤₂↓`) and upward (`≤₂↑`) decomposition of `≤₂` (Part I). -/
  leR2_down : O → O → Prop
  leR2_up : O → O → Prop
  leR2_iff_down_up : ∀ {a b : O}, a < b → (leR 2 a b ↔ leR2_down a b ∧ leR2_up a b)
  leR2_down_iff : ∀ {a b : O}, a < b →
    (leR2_down a b ↔ ∀ (X Y : Set O), X.Finite → Y.Finite →
      IsClosed ρ X → IsClosed ρ Y →
      (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
      ∃ h : O → O, IsCovering leR ρ (X ∪ Y) h ∧
        (∀ x ∈ X, h x = x) ∧ (∀ y ∈ Y, h y < a) ∧
        (∀ y ∈ Y, leR 1 y b → leR 1 (h y) a))
  leA2_down : O → O → Prop
  leA2_up : O → O → Prop
  leA2_iff_down_up : ∀ {a b : O}, a < b → (leA 2 a b ↔ leA2_down a b ∧ leA2_up a b)
  leA2_down_iff : ∀ {a b : O}, a < b →
    (leA2_down a b ↔ ∀ (X Y : Set O), X.Finite → Y.Finite →
      IsClosed α X → IsClosed α Y →
      (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
      ∃ h : O → O, IsCovering leA α (X ∪ Y) h ∧
        (∀ x ∈ X, h x = x) ∧ (∀ y ∈ Y, h y < a) ∧
        (∀ y ∈ Y, leA 1 y b → leA 1 (h y) a))
  /-- `X₀`-reduction for coverings (Part I Lemma 3.9): to cover `X ∪ Y` fixing `X`,
  it suffices to cover `X₀ ∪ Y` fixing `X₀` and mapping `Y` above `X`, where `X₀`
  contains all `x ∈ X` with `∃ y ∈ Y, le 2 x y` (plus a base element). -/
  cover_extend_R : ∀ {X X₀ Y : Set O} {a b : O} {h : O → O},
    X₀ ⊆ X ∪ {a} → (∀ x ∈ X, (∃ y ∈ Y, leR 2 x y) → x ∈ X₀) →
    (∀ x ∈ X, x < b) →
    IsCovering leR ρ (X₀ ∪ Y) h →
    (∀ x ∈ X₀, h x = x) → (∀ x ∈ X, ∀ y ∈ Y, x < h y) →
    (∀ y ∈ Y, h y < b) →
    ∃ f : O → O, IsCovering leR ρ (X ∪ Y) f ∧
      (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y = h y)
  cover_extend_A : ∀ {X X₀ Y : Set O} {b : O} {h : O → O},
    X₀ ⊆ X ∪ {0} → (∀ x ∈ X, (∃ y ∈ Y, leA 2 x y) → x ∈ X₀) →
    (∀ x ∈ X, x < b) →
    IsCovering leA α (X₀ ∪ Y) h →
    (∀ x ∈ X₀, h x = x) → (∀ x ∈ X, ∀ y ∈ Y, x < h y) →
    (∀ y ∈ Y, h y < b) →
    ∃ f : O → O, IsCovering leA α (X ∪ Y) f ∧
      (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y = h y)
  /-- Upward `≤₂↑` transfer between `R_α` and `J_ξ ⊆ R_ρ` (Lemma 3.10 + cofinal family). -/
  leR2_up_of_leA2 : ∀ {ξ lam' lam : O}, (ξ : WithTop O) < θ₂ →
    1 ≤ lam' → lam' < lam → inJbar ξ (ν ξ + κ α * (lam / α) + κ (lam % α)) →
    (∀ σ τ, 1 ≤ σ → σ ≤ τ → τ < lam → ∀ k, k = 1 ∨ k = 2 →
      (leA k σ τ ↔ leR k (ν ξ + κ α * (σ / α) + κ (σ % α)) (ν ξ + κ α * (τ / α) + κ (τ % α)))) →
    leA 2 lam' lam → leR2_up (ν ξ + κ α * (lam' / α) + κ (lam' % α)) (ν ξ + κ α * (lam / α) + κ (lam % α))
  leA2_up_of_leR2 : ∀ {ξ lam' lam : O}, (ξ : WithTop O) < θ₂ →
    1 ≤ lam' → lam' < lam → inJbar ξ (ν ξ + κ α * (lam / α) + κ (lam % α)) →
    (∀ σ τ, 1 ≤ σ → σ ≤ τ → τ < lam → ∀ k, k = 1 ∨ k = 2 →
      (leA k σ τ ↔ leR k (ν ξ + κ α * (σ / α) + κ (σ % α)) (ν ξ + κ α * (τ / α) + κ (τ % α)))) →
    leR 2 (ν ξ + κ α * (lam' / α) + κ (lam' % α)) (ν ξ + κ α * (lam / α) + κ (lam % α)) →
    leA2_up lam' lam
  /-- Part I Lemma 8.6(14): `ν_ξ ≤^ρ_2↑ ν_{ξ+1}`. -/
  ν_leR2_up_succ : ∀ {ξ : O}, ((ξ + 1 : O) : WithTop O) < θ₂ →
    leR2_up (ν ξ) (ν (ξ + 1))
  /-- First Recurrence Theorem for `≤₂` (Part I): `J̄_{ζ + ω^η} ≅_ρ J̄_{ω^η}`. -/
  first_recurrence_row2 : ∀ {ζ η : O}, ((ζ + ω ^ η : O) : WithTop O) < θ₂ →
    IsIso leR ρ {x | inJbar (ζ + ω ^ η) x} {x | inJbar (ω ^ η) x}
      (fun x => ν (ω ^ η) + (x - ν (ζ + ω ^ η)))
  /-- Shift isomorphism on `J_ξ` (Part I Main Structural Lemma / `ν_ξ` shift). -/
  J_shift_iso : ∀ {ξ₁ ξ₂ β : O}, (ξ₁ : WithTop O) < θ₂ → (ξ₂ : WithTop O) < θ₂ →
    (∀ t < β, inJ ξ₁ (ν ξ₁ + t) ∧ inJ ξ₂ (ν ξ₂ + t)) →
    IsIso leR ρ {x | ν ξ₁ ≤ x ∧ x < ν ξ₁ + β} {x | ν ξ₂ ≤ x ∧ x < ν ξ₂ + β}
      (fun x => ν ξ₂ + (x - ν ξ₁))
  /-- `R_α` `≤^α_1`-component structure `(θ₁^α, κ^α, maxI^α)` (Part I §§5, 7, 8 for `R_α`). -/
  θ₁A : WithTop O
  κA : O → O
  κA_strictMono : StrictMono κA
  κA_isNormal : IsNormal κA
  inIA : O → O → Prop
  inIA_κA : ∀ β : O, (β : WithTop O) < θ₁A → inIA β (κA β)
  inIA_bounded_max : ∀ β : O, ((β + 1 : O) : WithTop O) < θ₁A →
    ∃ m, inIA β m ∧ ∀ x, inIA β x → x ≤ m
  inIA_unbounded_iff : ∀ β : O, (β : WithTop O) < θ₁A →
    ((∀ x, κA β ≤ x → inIA β x) ↔ ((β + 1 : O) : WithTop O) = θ₁A)
  inIA_zero : ∀ x, inIA 0 x ↔ x = 0
  inIA_α : ∀ x, inIA α x ↔ x = α
  inIA_leA1 : ∀ {β x : O}, (β : WithTop O) < θ₁A → inIA β x → leA 1 (κA β) x
  inIA_succ_mul_add : ∀ {β m : O}, ((β + 1 : O) : WithTop O) < θ₁A →
    inIA β m → (∀ x, inIA β x → x ≤ m) →
    (∃ m', inIA (β + α) m' ∧ (∀ x, inIA (β + α) x → x ≤ m') ∧ m' = m + α) ∧
    (∀ γ < α, ∃ m', inIA (β + γ) m' ∧ (∀ x, inIA (β + γ) x → x ≤ m') ∧ m' = m + γ)
  inIA_succ_mul_κA : ∀ {β m : O}, ((β + 1 : O) : WithTop O) < θ₁A →
    inIA β m → (∀ x, inIA β x → x ≤ m) →
    (∃ d, m = α * (d + 1)) → 0 < β → m = κA β
  inIA_unbounded_eps : ∀ {η : O}, IsSuccLimit η → ((α * η + 1 : O) : WithTop O) = θ₁A →
    (ω : O) ^ (α * η) = α * η ∧ α < α * η
  inIA_closed_dom : ∀ {ξ β x : O}, (ξ : WithTop O) < θ₂ → (β : WithTop O) < θ₁A →
    inIA β x → inJbar ξ (ν ξ + κ α * (x / α) + κ (x % α)) →
    ∀ y, inIA β y → inJbar ξ (ν ξ + κ α * (y / α) + κ (y % α))
  inIA_partition : ∀ x : O, ∃ β : O, (β : WithTop O) < θ₁A ∧ inIA β x
  inIA_disjoint_lt : ∀ {β₁ β₂ x y : O}, (β₁ : WithTop O) < θ₁A → (β₂ : WithTop O) < θ₁A →
    β₁ < β₂ → inIA β₁ x → inIA β₂ y → x < y

end Context

/-! ### 2. Carlson §3 Definition 3.1: `ι_ξ`, `ϕ_ξ`, `J'_ξ`, and all 9 structural observations -/

namespace CarlsonPart2Context

variable (C : CarlsonPart2Context)

theorem α_indecomp : AddIndecomp C.α := AddIndecomp.of_epsilon C.α_eps

theorem α_pos : 0 < C.α := C.α_indecomp.pos

theorem κα_pos : 0 < C.κ C.α := C.κα_indecomp.pos

theorem ρ_pos : 0 < C.ρ := C.ρ_indecomp.pos

/-- **Definition 3.1 (`ι_ξ`)**: Order-reduction map `ι_ξ (α * δ + γ) = ν_ξ + κ_α * δ + κ_γ`
(for `γ < α`), written uniformly via `Ordinal.div_add_mod`. -/
noncomputable def iota (ξ σ : O) : O :=
  C.ν ξ + C.κ C.α * (σ / C.α) + C.κ (σ % C.α)

/-- Domain of `ι_ξ`: ordinals `σ` such that `ι_ξ(σ) ∈ J̄_ξ`. -/
def domIota (ξ σ : O) : Prop :=
  C.inJbar ξ (C.iota ξ σ)

/-- **Definition 3.1 (`J'_ξ`)**: elements of `J̄_ξ` of the form `ν_ξ + κ_α * δ + κ_γ` (`γ < α`). -/
def JPrime (ξ x : O) : Prop :=
  ∃ σ, C.domIota ξ σ ∧ C.iota ξ σ = x

/-- **Definition 3.1 (`ϕ_ξ`)**: Retraction `ϕ_ξ (ν_ξ + κ_α * δ + χ) = α * δ + index χ`
(for `χ < κ_α`). -/
noncomputable def phi (ξ x : O) : O :=
  C.α * ((x - C.ν ξ) / C.κ C.α) + C.index ((x - C.ν ξ) % C.κ C.α)

/-- **Observation 1**: `ι_ξ (α * δ + γ) = ν_ξ + κ_α * δ + κ_γ` for `γ < α`. -/
theorem iota_mul_add (ξ δ γ : O) (hγ : γ < C.α) :
    C.iota ξ (C.α * δ + γ) = C.ν ξ + C.κ C.α * δ + C.κ γ := by
  unfold iota
  rw [mul_add_div_eq C.α_pos hγ, mul_add_mod_eq C.α_pos hγ]

theorem iota_mul (ξ δ : O) : C.iota ξ (C.α * δ) = C.ν ξ + C.κ C.α * δ := by
  have h := C.iota_mul_add ξ δ 0 C.α_pos
  simpa [C.κ_zero] using h

theorem iota_zero (ξ : O) : C.iota ξ 0 = C.ν ξ := by
  simpa using C.iota_mul ξ 0

theorem iota_mul_add_eq_iota_add (ξ δ γ : O) (hγ : γ < C.α) :
    C.iota ξ (C.α * δ + γ) = C.iota ξ (C.α * δ) + C.κ γ := by
  rw [C.iota_mul_add ξ δ γ hγ, C.iota_mul ξ δ]

/-- **Observation 2**: If `α ∣ σ` then `κ_α ∣ ι_ξ(σ)`. -/
theorem iota_dvd_of_dvd {ξ σ : O} (hξ : (ξ : WithTop O) < C.θ₂) (hσ : C.α ∣ σ) :
    C.κ C.α ∣ C.iota ξ σ := by
  rcases hσ with ⟨δ, rfl⟩
  rw [C.iota_mul]
  exact add_dvd_of_dvd (C.ν_dvd ξ hξ) (dvd_mul_right _ _)

/-- `ϕ_ξ (ν_ξ + κ_α * δ + χ) = α * δ + index χ` for `χ < κ_α`. -/
theorem phi_mul_add (ξ δ χ : O) (hχ : χ < C.κ C.α) :
    C.phi ξ (C.ν ξ + C.κ C.α * δ + χ) = C.α * δ + C.index χ := by
  unfold phi
  have hsub : C.ν ξ + C.κ C.α * δ + χ - C.ν ξ = C.κ C.α * δ + χ := by
    rw [add_assoc, Ordinal.add_sub_cancel]
  rw [hsub, mul_add_div_eq C.κα_pos hχ, mul_add_mod_eq C.κα_pos hχ]

theorem α_ge_omega : ω ≤ C.α := by
  have hpos : (0 : O) < C.α := C.α_pos
  have h1 : (1 : O) ≤ C.α := Order.one_le_iff_pos.2 hpos
  calc (ω : O) = ω ^ (1 : O) := (opow_one ω).symm
    _ ≤ ω ^ C.α := Ordinal.opow_le_opow_right omega0_pos h1
    _ = C.α := C.α_eps

theorem one_lt_α : (1 : O) < C.α := one_lt_omega0.trans_le C.α_ge_omega

theorem α_isSuccLimit : IsSuccLimit C.α := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff_ne_bot.2 C.α_pos.ne', fun b hb => ?_⟩
  have hsucc : Order.succ b < C.α := by
    rw [Order.succ_eq_add_one]; exact C.α_indecomp.add_lt hb.lt C.one_lt_α
  exact hb.2 (Order.lt_succ b) hsucc

theorem index_zero : C.index 0 = 0 := by
  have h := C.index_κ 0 C.α_pos
  rwa [C.κ_zero] at h

theorem phi_mul (ξ δ : O) : C.phi ξ (C.ν ξ + C.κ C.α * δ) = C.α * δ := by
  have h := C.phi_mul_add ξ δ 0 C.κα_pos
  simpa [C.index_zero] using h

theorem phi_ν (ξ : O) : C.phi ξ (C.ν ξ) = 0 := by
  simpa using C.phi_mul ξ 0

/-- **Observation 3**: If `μ ∈ J̄_ξ` is divisible by `κ_α`, then `μ ∈ J'_ξ`,
`ι_ξ(ϕ_ξ(μ)) = μ`, and `α ∣ ϕ_ξ(μ)`. -/
theorem iota_phi_of_dvd {ξ μ : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hge : C.ν ξ ≤ μ) (hdvd : C.κ C.α ∣ μ) :
    C.iota ξ (C.phi ξ μ) = μ ∧ C.α ∣ C.phi ξ μ := by
  have hsub_dvd : C.κ C.α ∣ μ - C.ν ξ := sub_dvd_of_dvd (C.ν_dvd ξ hξ) hdvd
  rcases hsub_dvd with ⟨δ, hδ⟩
  have hμ : μ = C.ν ξ + C.κ C.α * δ := by
    rw [← hδ, Ordinal.add_sub_cancel_of_le hge]
  rw [hμ, C.phi_mul, C.iota_mul]
  exact ⟨rfl, dvd_mul_right _ _⟩

theorem mem_JPrime_of_dvd {ξ μ : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hμ : C.inJbar ξ μ) (hdvd : C.κ C.α ∣ μ) :
    C.JPrime ξ μ := by
  have h := C.iota_phi_of_dvd hξ (C.inJbar_ge hμ) hdvd
  exact ⟨C.phi ξ μ, by simpa [domIota, h.1] using hμ, h.1⟩

/-- **Observation 4a**: `ι_ξ` is strictly increasing. -/
theorem iota_strictMono (ξ : O) : StrictMono (C.iota ξ) := by
  intro σ₁ σ₂ hlt
  have h1 : σ₁ = C.α * (σ₁ / C.α) + σ₁ % C.α := (Ordinal.div_add_mod σ₁ C.α).symm
  have h2 : σ₂ = C.α * (σ₂ / C.α) + σ₂ % C.α := (Ordinal.div_add_mod σ₂ C.α).symm
  have hr1 : σ₁ % C.α < C.α := Ordinal.mod_lt σ₁ C.α_pos.ne'
  have hr2 : σ₂ % C.α < C.α := Ordinal.mod_lt σ₂ C.α_pos.ne'
  rw [h1, h2, mul_add_lt_iff hr1 hr2] at hlt
  unfold iota
  rw [add_assoc, add_assoc]
  apply (Ordinal.isNormal_add_right (C.ν ξ)).strictMono
  rw [mul_add_lt_iff (C.κ_strictMono hr1) (C.κ_strictMono hr2)]
  rcases hlt with hq | ⟨hq, hr⟩
  · exact Or.inl hq
  · exact Or.inr ⟨hq, C.κ_strictMono hr⟩

/-- **Observation 4b**: `ι_ξ` is continuous (a normal function). -/
theorem iota_isNormal (ξ : O) : IsNormal (C.iota ξ) := by
  rw [Order.isNormal_iff]
  refine ⟨C.iota_strictMono ξ, ?_⟩
  intro l hl a ha
  have hmod : l % C.α < C.α := Ordinal.mod_lt l C.α_pos.ne'
  rcases eq_or_lt_of_le (zero_le (a := l % C.α)) with h0 | hpos
  · have hlq : l = C.α * (l / C.α) := by
      have := Ordinal.div_add_mod l C.α
      rw [← h0, add_zero] at this
      exact this.symm
    rw [hlq, C.iota_mul]
    have hqpos : 0 < l / C.α := by
      by_contra hq0
      have hqe : l / C.α = 0 := le_zero_iff.1 (not_lt.1 hq0)
      rw [hqe, mul_zero] at hlq
      exact hl.ne_bot hlq
    rcases Ordinal.zero_or_succ_or_isSuccLimit (l / C.α) with hq0 | ⟨q', hqq'⟩ | hqlim
    · exact absurd hq0 hqpos.ne'
    · rw [Order.succ_eq_add_one] at hqq'
      rw [← hqq', mul_add_one, ← add_assoc]
      have hnorm : IsNormal (fun γ => C.ν ξ + C.κ C.α * q' + C.κ γ) :=
        (Ordinal.isNormal_add_right _).comp C.κ_isNormal
      exact (Order.isNormal_iff.1 hnorm).2 C.α C.α_isSuccLimit a fun γ hγ => by
        have hlt : C.α * q' + γ < l := by
          rw [hlq, ← hqq', mul_add_one]
          exact (Ordinal.isNormal_add_right _).strictMono hγ
        simpa [C.iota_mul_add ξ q' γ hγ] using ha (C.α * q' + γ) hlt
    · have hnorm : IsNormal (fun q => C.ν ξ + C.κ C.α * q) :=
        (Ordinal.isNormal_add_right _).comp (Ordinal.isNormal_mul_right C.κα_pos)
      exact (Order.isNormal_iff.1 hnorm).2 (l / C.α) hqlim a fun q hq => by
        have hlt : C.α * q < l := by
          rw [hlq]; exact (Ordinal.isNormal_mul_right C.α_pos).strictMono hq
        simpa [C.iota_mul ξ q] using ha (C.α * q) hlt
  · have hrm_lim : IsSuccLimit (l % C.α) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨not_isMin_iff_ne_bot.2 hpos.ne', fun b hb => ?_⟩
      have hlt : b < l % C.α := hb.lt
      have hsucc_lt : Order.succ b < l % C.α := by
        by_contra hge
        have heq : l % C.α = Order.succ b := le_antisymm (not_lt.1 hge) (Order.succ_le_of_lt hlt)
        set p := C.α * (l / C.α) + b
        have hl_eq : l = Order.succ p := by
          calc l = C.α * (l / C.α) + l % C.α := (Ordinal.div_add_mod l C.α).symm
            _ = C.α * (l / C.α) + (b + 1) := by rw [heq, Order.succ_eq_add_one]
            _ = (C.α * (l / C.α) + b) + 1 := (add_assoc _ _ _).symm
            _ = Order.succ p := (Order.succ_eq_add_one p).symm
        exact hl.2 p (hl_eq ▸ Order.covBy_succ p)
      exact hb.2 (Order.lt_succ b) hsucc_lt
    unfold iota
    have hnorm : IsNormal (fun γ => C.ν ξ + C.κ C.α * (l / C.α) + C.κ γ) :=
      (Ordinal.isNormal_add_right _).comp C.κ_isNormal
    exact (Order.isNormal_iff.1 hnorm).2 (l % C.α) hrm_lim a fun γ hγ => by
      have hlt : C.α * (l / C.α) + γ < l := by
        calc C.α * (l / C.α) + γ < C.α * (l / C.α) + l % C.α :=
              (Ordinal.isNormal_add_right _).strictMono hγ
          _ = l := Ordinal.div_add_mod l C.α
      simpa [C.iota_mul_add ξ (l / C.α) γ (hγ.trans hmod)] using ha (C.α * (l / C.α) + γ) hlt

/-- **Observation 5**: `ϕ_ξ` is weakly order preserving on `[ν_ξ, ∞)`. -/
theorem phi_mono {ξ x y : O} (hx : C.ν ξ ≤ x) (hxy : x ≤ y) :
    C.phi ξ x ≤ C.phi ξ y := by
  have hsub : x - C.ν ξ ≤ y - C.ν ξ := by
    rw [← (Ordinal.isNormal_add_right (C.ν ξ)).strictMono.le_iff_le,
      Ordinal.add_sub_cancel_of_le hx, Ordinal.add_sub_cancel_of_le (hx.trans hxy)]
    exact hxy
  unfold phi
  set a := x - C.ν ξ
  set b := y - C.ν ξ
  have ha : a = C.κ C.α * (a / C.κ C.α) + a % C.κ C.α := (Ordinal.div_add_mod a (C.κ C.α)).symm
  have hb : b = C.κ C.α * (b / C.κ C.α) + b % C.κ C.α := (Ordinal.div_add_mod b (C.κ C.α)).symm
  have hra : a % C.κ C.α < C.κ C.α := Ordinal.mod_lt a C.κα_pos.ne'
  have hrb : b % C.κ C.α < C.κ C.α := Ordinal.mod_lt b C.κα_pos.ne'
  rcases hsub.eq_or_lt with heq | hlt
  · rw [heq]
  · rw [ha, hb, mul_add_lt_iff hra hrb] at hlt
    rcases hlt with hq | ⟨hq, hr⟩
    · exact (C.α_indecomp.add_lt_mul_of_lt hq (C.index_lt _ hra)).le.trans le_self_add
    · rw [hq]
      exact add_le_add_right (C.index_mono hr.le hrb) _

/-- **Observation 6a**: `ϕ_ξ (ι_ξ σ) = σ` for all `σ`. -/
theorem phi_iota (ξ σ : O) : C.phi ξ (C.iota ξ σ) = σ := by
  have hmod : σ % C.α < C.α := Ordinal.mod_lt σ C.α_pos.ne'
  unfold iota
  rw [C.phi_mul_add ξ (σ / C.α) (C.κ (σ % C.α)) (C.κ_strictMono hmod),
    C.index_κ (σ % C.α) hmod, Ordinal.div_add_mod]

/-- **Observation 6b**: `ϕ_ξ (μ + χ) = ϕ_ξ μ + index χ` whenever `ν_ξ ≤ μ`, `κ_α ∣ μ`, `χ < κ_α`. -/
theorem phi_add_small {ξ μ χ : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hge : C.ν ξ ≤ μ) (hdvd : C.κ C.α ∣ μ) (hχ : χ < C.κ C.α) :
    C.phi ξ (μ + χ) = C.phi ξ μ + C.index χ := by
  rcases sub_dvd_of_dvd (C.ν_dvd ξ hξ) hdvd with ⟨δ, hδ⟩
  have hμ : μ = C.ν ξ + C.κ C.α * δ := by rw [← hδ, Ordinal.add_sub_cancel_of_le hge]
  rw [hμ, C.phi_mul_add ξ δ χ hχ, C.phi_mul ξ δ]

/-- **Observation 7**: `ι_ξ (ϕ_ξ x) ≤ x` for all `x ≥ ν_ξ`, so `ι_ξ(λ)` is the least `x ≥ ν_ξ`
with `ϕ_ξ(x) = λ`. -/
theorem iota_phi_le {ξ x : O} (hx : C.ν ξ ≤ x) : C.iota ξ (C.phi ξ x) ≤ x := by
  set a := x - C.ν ξ
  have hra : a % C.κ C.α < C.κ C.α := Ordinal.mod_lt a C.κα_pos.ne'
  have hi : C.index (a % C.κ C.α) < C.α := C.index_lt _ hra
  unfold phi
  rw [C.iota_mul_add ξ (a / C.κ C.α) (C.index (a % C.κ C.α)) hi]
  calc C.ν ξ + C.κ C.α * (a / C.κ C.α) + C.κ (C.index (a % C.κ C.α))
      ≤ C.ν ξ + C.κ C.α * (a / C.κ C.α) + a % C.κ C.α :=
        add_le_add_right (C.κ_index_le _ hra) _
    _ = C.ν ξ + (C.κ C.α * (a / C.κ C.α) + a % C.κ C.α) := add_assoc _ _ _
    _ = C.ν ξ + a := by rw [Ordinal.div_add_mod]
    _ = x := Ordinal.add_sub_cancel_of_le hx

theorem iota_le_of_phi_eq {ξ lam x : O} (hx : C.ν ξ ≤ x) (h : C.phi ξ x = lam) :
    C.iota ξ lam ≤ x := h ▸ C.iota_phi_le hx

/-- **Observation 8**: If `Z` is `α`-closed, then `ι_ξ '' Z` is `κ_α`-closed. -/
theorem isClosed_image_iota {ξ : O} (hξ : (ξ : WithTop O) < C.θ₂) {Z : Set O}
    (hZ : IsClosed C.α Z) : IsClosed (C.κ C.α) (C.iota ξ '' Z) := by
  rintro x ⟨σ, hσ, rfl⟩
  have hmod : σ % C.α < C.α := Ordinal.mod_lt σ C.α_pos.ne'
  have hqmem : C.α * (σ / C.α) ∈ Z := hZ σ hσ
  have hdvd : C.κ C.α ∣ C.iota ξ (C.α * (σ / C.α)) :=
    C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)
  rcases hdvd with ⟨q, hq⟩
  have hmul : C.iota ξ σ = C.κ C.α * q + C.κ (σ % C.α) := by
    rw [← hq, C.iota_mul, iota]
  have hdiv : C.iota ξ σ / C.κ C.α = q := by
    rw [hmul, mul_add_div_eq C.κα_pos (C.κ_strictMono hmod)]
  rw [hdiv, ← hq]
  exact ⟨C.α * (σ / C.α), hqmem, rfl⟩

/-- **Observation 9**: If `Z ⊆ [ν_ξ, ∞)` is `κ_α`-closed, then `ϕ_ξ '' Z` is `α`-closed. -/
theorem isClosed_image_phi {ξ : O} (hξ : (ξ : WithTop O) < C.θ₂) {Z : Set O}
    (hZge : ∀ x ∈ Z, C.ν ξ ≤ x) (hZ : IsClosed (C.κ C.α) Z) :
    IsClosed C.α (C.phi ξ '' Z) := by
  rintro y ⟨x, hx, rfl⟩
  have hqmem : C.κ C.α * (x / C.κ C.α) ∈ Z := hZ x hx
  have hge : C.ν ξ ≤ x := hZge x hx
  have hge_q : C.ν ξ ≤ C.κ C.α * (x / C.κ C.α) := by
    rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
    rw [hqν] at hge ⊢
    exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hge) _
  have hmod : (x - C.ν ξ) % C.κ C.α < C.κ C.α := Ordinal.mod_lt _ C.κα_pos.ne'
  have hphi_div : C.phi ξ x / C.α = (x - C.ν ξ) / C.κ C.α := by
    unfold phi
    exact mul_add_div_eq C.α_pos (C.index_lt _ hmod)
  rw [hphi_div]
  refine ⟨C.κ C.α * (x / C.κ C.α), hqmem, ?_⟩
  rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
  have hsub_q : C.κ C.α * (x / C.κ C.α) - C.ν ξ = C.κ C.α * ((x - C.ν ξ) / C.κ C.α) := by
    have h2 : x / C.κ C.α = qν + (x - C.ν ξ) / C.κ C.α := by
      have hx_eq : x = C.κ C.α * (qν + (x - C.ν ξ) / C.κ C.α) + (x - C.ν ξ) % C.κ C.α := by
        rw [mul_add, ← hqν, add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le hge]
      calc x / C.κ C.α
          = (C.κ C.α * (qν + (x - C.ν ξ) / C.κ C.α) + (x - C.ν ξ) % C.κ C.α) / C.κ C.α := by
            rw [← hx_eq]
        _ = qν + (x - C.ν ξ) / C.κ C.α := mul_add_div_eq C.κα_pos hmod
    rw [h2, mul_add, ← hqν, Ordinal.add_sub_cancel]
  have h_eq : C.κ C.α * (x / C.κ C.α) = C.ν ξ + C.κ C.α * ((x - C.ν ξ) / C.κ C.α) := by
    rw [← hsub_q, Ordinal.add_sub_cancel_of_le hge_q]
  rw [h_eq, C.phi_mul]

/-- Downward closure of `domIota ξ`. -/
theorem domIota_down {ξ σ τ : O} (hτ : C.domIota ξ τ) (hστ : σ ≤ τ) : C.domIota ξ σ :=
  C.inJbar_down hτ (by rw [← C.iota_zero]; exact (C.iota_strictMono ξ).monotone (zero_le (a := σ)))
    ((C.iota_strictMono ξ).monotone hστ)

/-- `ϕ_ξ⁻¹[[0, λ]] = [ν_ξ, ν_ξ + κ_α * δ + κ_{γ+1})` when `λ = α * δ + γ` (`γ < α`). -/
theorem mem_preimage_phi_Icc_iff {ξ lam x : O} (hge : C.ν ξ ≤ x) :
    C.phi ξ x ≤ lam ↔
      x < C.ν ξ + C.κ C.α * (lam / C.α) + C.κ (lam % C.α + 1) := by
  have hmod_l : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
  have hmod_l_succ : lam % C.α + 1 < C.α := C.α_indecomp.add_lt hmod_l C.one_lt_α
  have hmod_x : (x - C.ν ξ) % C.κ C.α < C.κ C.α := Ordinal.mod_lt _ C.κα_pos.ne'
  set a := x - C.ν ξ
  have hx_eq : x = C.ν ξ + (C.κ C.α * (a / C.κ C.α) + a % C.κ C.α) := by
    rw [Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le hge]
  have hlam_eq : lam = C.α * (lam / C.α) + lam % C.α := (Ordinal.div_add_mod lam C.α).symm
  have hκ_succ : C.κ (lam % C.α + 1) < C.κ C.α := C.κ_strictMono hmod_l_succ
  constructor
  · intro hle
    rw [hx_eq, add_assoc]
    apply (Ordinal.isNormal_add_right (C.ν ξ)).strictMono
    rw [mul_add_lt_iff hmod_x hκ_succ]
    unfold phi at hle
    change C.α * (a / C.κ C.α) + C.index (a % C.κ C.α) ≤ lam at hle
    rw [hlam_eq] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · rw [mul_add_lt_iff (C.index_lt _ hmod_x) hmod_l] at hlt
      rcases hlt with hq | ⟨hq, hr⟩
      · exact Or.inl hq
      · refine Or.inr ⟨hq, ?_⟩
        by_contra! hge'
        have hidx := C.index_mono hge' hmod_x
        rw [C.index_κ (lam % C.α + 1) hmod_l_succ] at hidx
        exact (hr.trans_le (Order.le_succ _)).not_ge hidx
    · obtain ⟨hq, hr⟩ := mul_add_injective C.α_pos (C.index_lt _ hmod_x) hmod_l heq
      refine Or.inr ⟨hq, ?_⟩
      by_contra! hge'
      have hidx := C.index_mono hge' hmod_x
      rw [C.index_κ (lam % C.α + 1) hmod_l_succ] at hidx
      exact (lt_add_one (lam % C.α)).not_ge (hr ▸ hidx)
  · intro hlt
    rw [hx_eq, add_assoc] at hlt
    have hlt' := (Ordinal.isNormal_add_right (C.ν ξ)).strictMono.lt_iff_lt.1 hlt
    rw [mul_add_lt_iff hmod_x hκ_succ] at hlt'
    unfold phi
    change C.α * (a / C.κ C.α) + C.index (a % C.κ C.α) ≤ lam
    rw [hlam_eq]
    rcases hlt' with hq | ⟨hq, hr⟩
    · exact (C.α_indecomp.add_lt_mul_of_lt hq (C.index_lt _ hmod_x)).le.trans le_self_add
    · rw [hq]
      apply add_le_add_right
      by_contra! hgt
      have hle_succ : lam % C.α + 1 ≤ C.index (a % C.κ C.α) := Order.add_one_le_of_lt hgt
      have hκ_le := (C.κ_strictMono.monotone hle_succ).trans (C.κ_index_le _ hmod_x)
      exact hr.not_ge hκ_le

/-- `ϕ_ξ⁻¹[[0, λ]] ⊆ J̄_ξ` whenever `λ ∈ dom(ι_ξ)`, and `⊆ J_ξ` whenever `ι_ξ(λ) ∈ J_ξ`
(Part I Lemma 8.6(13)). -/
theorem inJbar_of_phi_le {ξ lam x : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlam : C.domIota ξ lam) (hge : C.ν ξ ≤ x) (hphi : C.phi ξ x ≤ lam) :
    C.inJbar ξ x := by
  have hlt := (C.mem_preimage_phi_Icc_iff hge).1 hphi
  have hmod_l : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
  have hblock := C.Jbar_block_closure hξ hmod_l hlam
  -- Compare `x` with `ν ξ + κ α * (lam / α) + κ (lam % α)`
  rcases le_or_gt x (C.iota ξ lam) with hle | hgt
  · exact C.inJbar_down hlam hge hle
  · -- `ν ξ + κ α * (lam / α) ≤ C.iota ξ lam < x < ν ξ + κ α * (lam / α) + κ (lam % α + 1)`
    have hbase : C.ν ξ + C.κ C.α * (lam / C.α) ≤ x := le_self_add.trans hgt.le
    set χ := x - (C.ν ξ + C.κ C.α * (lam / C.α))
    have hx_eq : C.ν ξ + C.κ C.α * (lam / C.α) + χ = x := Ordinal.add_sub_cancel_of_le hbase
    have hχ : χ < C.κ (lam % C.α + 1) := by
      rw [← hx_eq] at hlt
      exact (Ordinal.isNormal_add_right _).strictMono.lt_iff_lt.1 hlt
    exact hx_eq ▸ hblock χ hχ

theorem inJ_of_phi_le {ξ lam x : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlam : C.inJ ξ (C.iota ξ lam)) (hge : C.ν ξ ≤ x) (hphi : C.phi ξ x ≤ lam) :
    C.inJ ξ x := by
  have hlt := (C.mem_preimage_phi_Icc_iff hge).1 hphi
  have hmod_l : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
  have hblock := C.J_block_closure hξ hmod_l hlam
  rcases le_or_gt x (C.iota ξ lam) with hle | hgt
  · exact C.inJ_down hlam hge hle
  · have hbase : C.ν ξ + C.κ C.α * (lam / C.α) ≤ x := le_self_add.trans hgt.le
    set χ := x - (C.ν ξ + C.κ C.α * (lam / C.α))
    have hx_eq : C.ν ξ + C.κ C.α * (lam / C.α) + χ = x := Ordinal.add_sub_cancel_of_le hbase
    have hχ : χ < C.κ (lam % C.α + 1) := by
      rw [← hx_eq] at hlt
      exact (Ordinal.isNormal_add_right _).strictMono.lt_iff_lt.1 hlt
    exact hx_eq ▸ hblock χ hχ

end CarlsonPart2Context

/-! ### 3. Carlson §3 Lemma 3.2 (Parts 1, 2, 3) and Theorem 3.3 (Order Reduction Theorem) -/

namespace CarlsonPart2Context

variable (C : CarlsonPart2Context)

/-- Inductive hypothesis `(⋆)` of Lemma 3.2 / Theorem 3.3 up to `lam`. -/
def OrderRedHyp (ξ lam : O) : Prop :=
  ∀ σ τ, 1 ≤ σ → σ ≤ τ → τ ≤ lam → ∀ k, k = 1 ∨ k = 2 →
    (C.leA k σ τ ↔ C.leR k (C.iota ξ σ) (C.iota ξ τ))

/-- Helper: every `κ_α`-embedding on a `κ_α`-closed set is also a `ρ`-embedding (since `ρ ∣ κ_α`). -/
theorem isEmbed_ρ_of_isEmbed_κα {X : Set O} {h : O → O} (hX : IsClosed (C.κ C.α) X)
    (hEmbed : IsEmbed (C.κ C.α) X h) :
    IsEmbed C.ρ X h := by
  refine ⟨hEmbed.1, ?_, ?_⟩
  · intro x hx hdvd
    set d := x / C.κ C.α
    set r := x % C.κ C.α
    have hr : r < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
    have hx_eq : x = C.κ C.α * d + r := (Ordinal.div_add_mod x (C.κ C.α)).symm
    have hmem : C.κ C.α * d ∈ X := hX x hx
    have hρ_dvd_mul : C.ρ ∣ C.κ C.α * d := dvd_mul_of_dvd_left C.ρ_dvd_κα d
    have hρ_dvd_r : C.ρ ∣ r := by
      have := sub_dvd_of_dvd hρ_dvd_mul (hx_eq ▸ hdvd)
      rwa [Ordinal.add_sub_cancel] at this
    have heq := hEmbed.2.2 d r hr (hx_eq ▸ hx) hmem
    rw [hx_eq, heq]
    have hdvd_h := hEmbed.2.1 (C.κ C.α * d) hmem (dvd_mul_right _ _)
    exact add_dvd_of_dvd (dvd_trans C.ρ_dvd_κα hdvd_h) hρ_dvd_r
  · intro q r hr hqr hq
    -- `ρ * q` and `ρ * q + r` have the same `κ_α`-quotient since `ρ ∣ κ_α` and `r < ρ`
    set d := (C.ρ * q) / C.κ C.α
    set s := (C.ρ * q) % C.κ C.α
    have hs : s < C.κ C.α := Ordinal.mod_lt _ C.κα_pos.ne'
    have hq_eq : C.ρ * q = C.κ C.α * d + s := (Ordinal.div_add_mod _ _).symm
    have hρ_lt_κα : C.ρ < C.κ C.α := by
      have h1 : (1 : O) ≤ C.κ C.α := Order.one_le_iff_pos.2 C.κα_pos
      have hρ_le_κρ : C.ρ ≤ C.κ C.ρ := C.κ_strictMono.id_le C.ρ
      exact hρ_le_κρ.trans_lt (C.κ_strictMono C.ρ_lt_α)
    have hsr : s + r < C.κ C.α := C.κα_indecomp.add_lt hs (hr.trans hρ_lt_κα)
    have hmem : C.κ C.α * d ∈ X := hX (C.ρ * q) hq
    have hqr_eq : C.ρ * q + r = C.κ C.α * d + (s + r) := by rw [hq_eq, add_assoc]
    have h1 := hEmbed.2.2 d s hs (hq_eq ▸ hq) hmem
    have h2 := hEmbed.2.2 d (s + r) hsr (hqr_eq ▸ hqr) hmem
    rw [hqr_eq, h2, ← add_assoc, ← h1, ← hq_eq]

/-- **Carlson (2016) Part II, Lemma 3.2 Part 1**:
Lift an `α`-covering `g : ϕ_ξ[Z] → lam` (with `g 0 = 0`) to a `ρ`-covering
`g' : Z → ι_ξ(lam)` which is a `κ_α`-embedding satisfying
`g'(μ + χ) = ι_ξ(g(ϕ_ξ(μ))) + χ` whenever `μ + χ ∈ Z`, `κ_α ∣ μ`, `χ < κ_α`. -/
theorem lemma_3_2_part1 {ξ lam : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlam : C.domIota ξ lam) (hHyp : C.OrderRedHyp ξ lam)
    {Z : Set O} (hZ_ge : ∀ x ∈ Z, C.ν ξ ≤ x) (hZ_phi : ∀ x ∈ Z, C.phi ξ x ≤ lam)
    (hZ_κα : IsClosed (C.κ C.α) Z) (hνZ : C.ν ξ ∈ Z)
    {g : O → O} (hg : IsCovering C.leA C.α (C.phi ξ '' Z) g)
    (hg0 : g 0 = 0) (hg_lt : ∀ y ∈ C.phi ξ '' Z, g y < lam) :
    ∃ g' : O → O,
      IsCovering C.leR C.ρ Z g' ∧
      IsEmbed (C.κ C.α) Z g' ∧
      (∀ x ∈ Z, g' x < C.iota ξ lam) ∧
      (∀ μ χ, C.κ C.α ∣ μ → χ < C.κ C.α → μ + χ ∈ Z →
        g' (μ + χ) = C.iota ξ (g (C.phi ξ μ)) + χ) := by
  let g' : O → O := fun x =>
    C.iota ξ (g (C.phi ξ (C.κ C.α * (x / C.κ C.α)))) + x % C.κ C.α
  have hg'_eq : ∀ μ χ, C.κ C.α ∣ μ → χ < C.κ C.α → μ + χ ∈ Z →
      g' (μ + χ) = C.iota ξ (g (C.phi ξ μ)) + χ := by
    intro μ χ hμ hχ _
    rcases hμ with ⟨q, rfl⟩
    simp only [g', mul_add_div_eq C.κα_pos hχ, mul_add_mod_eq C.κα_pos hχ]
  have hg'_dvd : ∀ x ∈ Z, C.κ C.α ∣ x → C.κ C.α ∣ g' x := by
    intro x hx hxd
    have h0 := hg'_eq x 0 hxd C.κα_pos (by simpa using hx)
    simp only [add_zero] at h0
    rw [h0]
    have hphi_dvd : C.α ∣ C.phi ξ x := (C.iota_phi_of_dvd hξ (hZ_ge x hx) hxd).2
    have hg_dvd : C.α ∣ g (C.phi ξ x) := hg.1.2.1 (C.phi ξ x) ⟨x, hx, rfl⟩ hphi_dvd
    exact C.iota_dvd_of_dvd hξ hg_dvd
  have hg'_strict : StrictMonoOn g' Z := by
    intro x hx y hy hxy
    set μ₁ := C.κ C.α * (x / C.κ C.α)
    set χ₁ := x % C.κ C.α
    set μ₂ := C.κ C.α * (y / C.κ C.α)
    set χ₂ := y % C.κ C.α
    have hχ₁ : χ₁ < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
    have hχ₂ : χ₂ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
    have hx_eq : x = μ₁ + χ₁ := (Ordinal.div_add_mod x (C.κ C.α)).symm
    have hy_eq : y = μ₂ + χ₂ := (Ordinal.div_add_mod y (C.κ C.α)).symm
    have hμ₁Z : μ₁ ∈ Z := hZ_κα x hx
    have hμ₂Z : μ₂ ∈ Z := hZ_κα y hy
    have h1 : g' x = C.iota ξ (g (C.phi ξ μ₁)) + χ₁ := by
      rw [hx_eq]; exact hg'_eq μ₁ χ₁ (dvd_mul_right _ _) hχ₁ (hx_eq ▸ hx)
    have h2 : g' y = C.iota ξ (g (C.phi ξ μ₂)) + χ₂ := by
      rw [hy_eq]; exact hg'_eq μ₂ χ₂ (dvd_mul_right _ _) hχ₂ (hy_eq ▸ hy)
    rw [h1, h2]
    have hμ₁_dvd : C.κ C.α ∣ C.iota ξ (g (C.phi ξ μ₁)) := by
      have h := hg'_dvd μ₁ hμ₁Z (dvd_mul_right _ _)
      have heq := hg'_eq μ₁ 0 (dvd_mul_right _ _) C.κα_pos (by simpa using hμ₁Z)
      simp only [add_zero] at heq
      exact heq ▸ h
    have hμ₂_dvd : C.κ C.α ∣ C.iota ξ (g (C.phi ξ μ₂)) := by
      have h := hg'_dvd μ₂ hμ₂Z (dvd_mul_right _ _)
      have heq := hg'_eq μ₂ 0 (dvd_mul_right _ _) C.κα_pos (by simpa using hμ₂Z)
      simp only [add_zero] at heq
      exact heq ▸ h
    rcases hμ₁_dvd with ⟨d₁, hd₁⟩
    rcases hμ₂_dvd with ⟨d₂, hd₂⟩
    rw [hd₁, hd₂, mul_add_lt_iff hχ₁ hχ₂]
    rw [hx_eq, hy_eq, mul_add_lt_iff hχ₁ hχ₂] at hxy
    rcases hxy with hq | ⟨hq, hr⟩
    · left
      have hμlt : μ₁ < μ₂ := (Ordinal.isNormal_mul_right C.κα_pos).strictMono hq
      have hphilt : C.phi ξ μ₁ < C.phi ξ μ₂ := by
        by_contra! hge
        have := (C.iota_strictMono ξ).monotone hge
        rw [(C.iota_phi_of_dvd hξ (hZ_ge μ₁ hμ₁Z) (dvd_mul_right _ _)).1,
            (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).1] at this
        exact hμlt.not_ge this
      have hglt : g (C.phi ξ μ₁) < g (C.phi ξ μ₂) :=
        hg.1.1 ⟨μ₁, hμ₁Z, rfl⟩ ⟨μ₂, hμ₂Z, rfl⟩ hphilt
      have hilt : C.iota ξ (g (C.phi ξ μ₁)) < C.iota ξ (g (C.phi ξ μ₂)) :=
        C.iota_strictMono ξ hglt
      rw [hd₁, hd₂] at hilt
      exact (Ordinal.isNormal_mul_right C.κα_pos).strictMono.lt_iff_lt.1 hilt
    · right
      have hμeq : μ₁ = μ₂ := congrArg (C.κ C.α * ·) hq
      have hdeq : d₁ = d₂ := by
        have h12 : C.κ C.α * d₁ = C.κ C.α * d₂ := by
          rw [← hd₁, hμeq, hd₂]
        exact (Ordinal.isNormal_mul_right C.κα_pos).strictMono.injective h12
      exact ⟨hdeq, hr⟩
  have hg'_embed_κα : IsEmbed (C.κ C.α) Z g' := by
    refine ⟨hg'_strict, hg'_dvd, ?_⟩
    intro q r hr hqr hq
    have h0 := hg'_eq (C.κ C.α * q) 0 (dvd_mul_right _ _) C.κα_pos (by simpa using hq)
    simp only [add_zero] at h0
    rw [hg'_eq (C.κ C.α * q) r (dvd_mul_right _ _) hr hqr, h0]
  have hg'_lt : ∀ x ∈ Z, g' x < C.iota ξ lam := by
    intro x hx
    set μ := C.κ C.α * (x / C.κ C.α)
    set χ := x % C.κ C.α
    have hχ : χ < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
    have hx_eq : x = μ + χ := (Ordinal.div_add_mod x (C.κ C.α)).symm
    have hμZ : μ ∈ Z := hZ_κα x hx
    have hge_μ : C.ν ξ ≤ μ := hZ_ge μ hμZ
    have h_g'x : g' x = C.iota ξ (g (C.phi ξ μ)) + χ := by
      rw [hx_eq]; exact hg'_eq μ χ (dvd_mul_right _ _) hχ (hx_eq ▸ hx)
    -- Show `phi ξ (g' x) < lam`
    have hμ_dvd_g' : C.κ C.α ∣ C.iota ξ (g (C.phi ξ μ)) := by
      have h := hg'_dvd μ hμZ (dvd_mul_right _ _)
      have heq := hg'_eq μ 0 (dvd_mul_right _ _) C.κα_pos (by simpa using hμZ)
      simp only [add_zero] at heq
      exact heq ▸ h
    have hge_g'μ : C.ν ξ ≤ C.iota ξ (g (C.phi ξ μ)) := by
      rw [← C.iota_zero]; exact (C.iota_strictMono ξ).monotone (zero_le)
    have hphi_g'x : C.phi ξ (g' x) < lam := by
      rw [h_g'x, C.phi_add_small hξ hge_g'μ hμ_dvd_g' hχ, C.phi_iota]
      have hphi_μ_dvd : C.α ∣ C.phi ξ μ := (C.iota_phi_of_dvd hξ hge_μ (dvd_mul_right _ _)).2
      rcases hphi_μ_dvd with ⟨d, hd⟩
      have hidx : C.index χ < C.α := C.index_lt χ hχ
      have hphi_x : C.phi ξ x = C.α * d + C.index χ := by
        rw [hx_eq, C.phi_add_small hξ hge_μ (dvd_mul_right _ _) hχ, hd]
      have hge_eq : g (C.α * d + C.index χ) = g (C.α * d) + C.index χ :=
        hg.1.2.2 d (C.index χ) hidx ⟨x, hx, hphi_x⟩ ⟨μ, hμZ, hd⟩
      rw [hd, ← hge_eq, ← hphi_x]
      exact hg_lt (C.phi ξ x) ⟨x, hx, rfl⟩
    by_contra! hge
    have hmono := C.phi_mono (by rw [← C.iota_zero]; exact (C.iota_strictMono ξ).monotone zero_le) hge
    rw [C.phi_iota] at hmono
    exact hphi_g'x.not_ge hmono
  have hg'_ν : g' (C.ν ξ) = C.ν ξ := by
    have h := hg'_eq (C.ν ξ) 0 (C.ν_dvd ξ hξ) C.κα_pos (by simpa using hνZ)
    simpa [C.phi_ν, hg0, C.iota_zero] using h
  refine ⟨g', ⟨C.isEmbed_ρ_of_isEmbed_κα hZ_κα hg'_embed_κα, ?_⟩, hg'_embed_κα, hg'_lt, hg'_eq⟩
  -- Check preservation of `leR k` for `k = 1, 2`
  intro k hk x hx y hy hxy
  rcases (C.leR_le k hk hxy).eq_or_lt with rfl | hlt
  · exact C.leR_refl k hk _
  set μ₁ := C.κ C.α * (x / C.κ C.α)
  set χ₁ := x % C.κ C.α
  set μ₂ := C.κ C.α * (y / C.κ C.α)
  set χ₂ := y % C.κ C.α
  have hχ₁ : χ₁ < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
  have hχ₂ : χ₂ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
  have hx_eq : x = μ₁ + χ₁ := (Ordinal.div_add_mod x (C.κ C.α)).symm
  have hy_eq : y = μ₂ + χ₂ := (Ordinal.div_add_mod y (C.κ C.α)).symm
  have hμ₁Z : μ₁ ∈ Z := hZ_κα x hx
  have hμ₂Z : μ₂ ∈ Z := hZ_κα y hy
  have hg'1 : g' x = C.iota ξ (g (C.phi ξ μ₁)) + χ₁ := by
    rw [hx_eq]; exact hg'_eq μ₁ χ₁ (dvd_mul_right _ _) hχ₁ (hx_eq ▸ hx)
  have hg'2 : g' y = C.iota ξ (g (C.phi ξ μ₂)) + χ₂ := by
    rw [hy_eq]; exact hg'_eq μ₂ χ₂ (dvd_mul_right _ _) hχ₂ (hy_eq ▸ hy)
  have h_g'μ₂_dvd : C.κ C.α ∣ C.iota ξ (g (C.phi ξ μ₂)) := by
    have h := hg'_dvd μ₂ hμ₂Z (dvd_mul_right _ _)
    have heq := hg'_eq μ₂ 0 (dvd_mul_right _ _) C.κα_pos (by simpa using hμ₂Z)
    simp only [add_zero] at heq
    exact heq ▸ h
  -- Case 1: `x = ν ξ`
  by_cases hxν : x = C.ν ξ
  · subst hxν
    rw [hg'_ν]
    have hg'y_lt : g' y < C.iota ξ lam := hg'_lt y hy
    have hg'y_ge : C.ν ξ ≤ g' y := by
      rw [← hg'_ν]; exact hg'_strict.monotoneOn hνZ hy hlt.le
    have hg'y_inJ : C.inJbar ξ (g' y) := C.inJbar_down hlam hg'y_ge hg'y_lt.le
    rcases hk with rfl | rfl
    · exact C.ν_leR1_Jbar hξ hg'y_inJ
    · -- `k = 2`: by RTSI, `χ₂ = 0`, so `g' y` is divisible by `κ α`, and `g' y < ι_ξ(lam)`
      have hχ₂0 : χ₂ = 0 := by
        by_contra hne
        have hpos : 0 < χ₂ := pos_iff_ne_zero.2 hne
        have hν_le_μ₂ : C.ν ξ ≤ μ₂ := by
          rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
          have hle : C.κ C.α * qν ≤ y := hqν ▸ hlt.le
          rw [hqν]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle) _
        exact C.rtsi_no_leR2_into_small (y / C.κ C.α) (C.ν ξ) χ₂ hν_le_μ₂ hpos hχ₂ (hy_eq ▸ hxy)
      have hy_dvd : C.κ C.α ∣ y := dvd_iff_mod_eq_zero.2 hχ₂0
      have hg'y_dvd : C.κ C.α ∣ g' y := hg'_dvd y hy hy_dvd
      -- `g' y < ι_ξ(lam)` and `inJbar ξ (ι_ξ(lam))` implies `inJ ξ (g' y)`
      have hg'y_J : C.inJ ξ (g' y) := by
        by_cases htop : ((ξ + 1 : O) : WithTop O) = C.θ₂
        · exact (C.inJ_eq_bar_of_top htop).2 hg'y_inJ
        · have hltθ : ((ξ + 1 : O) : WithTop O) < C.θ₂ := by
            rcases C.θ₂_shape with hinf | ⟨θ, _, _, hθ⟩
            · rw [hinf]; exact WithTop.coe_lt_top _
            · rw [hθ] at hξ htop ⊢
              have hξ' : ξ < θ + 1 := WithTop.coe_lt_coe.1 hξ
              have hne : ξ + 1 ≠ θ + 1 := fun heq => htop (by rw [heq])
              exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne (Order.add_one_le_of_lt hξ') hne)
          rw [C.inJ_of_succ_lt hltθ]
          exact ⟨hg'y_ge, hg'y_lt.trans_le ((C.inJbar_of_succ_lt hltθ).1 hlam).2⟩
      exact (C.ν_leR2_iff_dvd hξ hg'y_J).2 hg'y_dvd
  -- Now `ν ξ < x`
  have hν_lt_x : C.ν ξ < x := lt_of_le_of_ne (hZ_ge x hx) (Ne.symm hxν)
  -- Case 4: `χ₁ ≠ 0`
  by_cases hχ₁0 : χ₁ = 0
  · -- `χ₁ = 0`, so `x = μ₁` and `ν ξ < μ₁`
    have hx_eq' : x = μ₁ := by rw [hx_eq, hχ₁0, add_zero]
    have hμ₁_gt_ν : C.ν ξ < μ₁ := hx_eq' ▸ hν_lt_x
    have hphi_μ₁_pos : 1 ≤ C.phi ξ μ₁ := by
      rw [Order.one_le_iff_pos]
      by_contra h0
      have heq : C.phi ξ μ₁ = 0 := le_zero_iff.1 (not_lt.1 h0)
      have := (C.iota_phi_of_dvd hξ (hZ_ge μ₁ hμ₁Z) (dvd_mul_right _ _)).1
      rw [heq, C.iota_zero] at this
      exact hμ₁_gt_ν.ne' this.symm
    have hg_phi_μ₁_pos : 1 ≤ g (C.phi ξ μ₁) := by
      rw [Order.one_le_iff_pos, ← hg0]
      exact hg.1.1 ⟨C.ν ξ, hνZ, C.phi_ν ξ⟩ ⟨μ₁, hμ₁Z, rfl⟩ (Order.one_le_iff_pos.1 hphi_μ₁_pos)
    -- Case 2 vs Case 3: whether `χ₂ = 0` or `χ₂ ≠ 0`
    by_cases hχ₂0 : χ₂ = 0
    · -- Case 3: `χ₁ = 0` and `χ₂ = 0`
      have hy_eq' : y = μ₂ := by rw [hy_eq, hχ₂0, add_zero]
      rw [hg'1, hg'2, hχ₁0, hχ₂0, add_zero, add_zero]
      have hμ₁_eq : C.iota ξ (C.phi ξ μ₁) = μ₁ :=
        (C.iota_phi_of_dvd hξ (hZ_ge μ₁ hμ₁Z) (dvd_mul_right _ _)).1
      have hμ₂_eq : C.iota ξ (C.phi ξ μ₂) = μ₂ :=
        (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).1
      have hphi_le : C.phi ξ μ₁ ≤ C.phi ξ μ₂ := C.phi_mono (hZ_ge μ₁ hμ₁Z) (hx_eq' ▸ hy_eq' ▸ hlt.le)
      have hA : C.leA k (C.phi ξ μ₁) (C.phi ξ μ₂) :=
        (hHyp (C.phi ξ μ₁) (C.phi ξ μ₂) hphi_μ₁_pos hphi_le (hZ_phi μ₂ hμ₂Z) k hk).2
          (by rwa [hμ₁_eq, hμ₂_eq, ← hx_eq', ← hy_eq'])
      have hgA : C.leA k (g (C.phi ξ μ₁)) (g (C.phi ξ μ₂)) :=
        hg.2 k hk (C.phi ξ μ₁) ⟨μ₁, hμ₁Z, rfl⟩ (C.phi ξ μ₂) ⟨μ₂, hμ₂Z, rfl⟩ hA
      have hgle : g (C.phi ξ μ₁) ≤ g (C.phi ξ μ₂) := C.leA_le k hk hgA
      have hglam : g (C.phi ξ μ₂) ≤ lam := (hg_lt (C.phi ξ μ₂) ⟨μ₂, hμ₂Z, rfl⟩).le
      exact (hHyp (g (C.phi ξ μ₁)) (g (C.phi ξ μ₂)) hg_phi_μ₁_pos hgle hglam k hk).1 hgA
    · -- Case 2: `χ₁ = 0` and `χ₂ ≠ 0`
      have hχ₂_pos : 0 < χ₂ := pos_iff_ne_zero.2 hχ₂0
      have hq_le : x / C.κ C.α ≤ y / C.κ C.α := by
        have := hlt.le
        rw [hx_eq', hy_eq] at this
        by_contra! hgt
        exact (C.κα_indecomp.add_lt_mul_of_lt hgt hχ₂).not_ge this
      have hk1 : k = 1 := by
        rcases hk with rfl | rfl
        · rfl
        · exfalso
          exact C.rtsi_no_leR2_into_small (y / C.κ C.α) x χ₂
            (hx_eq' ▸ mul_le_mul_right hq_le _) hχ₂_pos hχ₂ (hy_eq ▸ hxy)
      subst hk1
      have h_le1_κ : C.leR 1 μ₁ (μ₂ + C.κ (C.index χ₂)) := by
        have hxy' : C.leR 1 (C.κ C.α * (x / C.κ C.α)) (C.κ C.α * (y / C.κ C.α) + χ₂) := by
          change C.leR 1 μ₁ (μ₂ + χ₂)
          rwa [← hx_eq', ← hy_eq]
        exact (C.rtsi_mul_to_small (x / C.κ C.α) (y / C.κ C.α) χ₂ hq_le hχ₂_pos hχ₂).1 hxy'
      have hμ₁_eq : C.iota ξ (C.phi ξ μ₁) = μ₁ :=
        (C.iota_phi_of_dvd hξ (hZ_ge μ₁ hμ₁Z) (dvd_mul_right _ _)).1
      have hμ₂_κ_eq : C.iota ξ (C.phi ξ μ₂ + C.index χ₂) = μ₂ + C.κ (C.index χ₂) := by
        rcases (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).2 with ⟨d, hd⟩
        have hidx : C.index χ₂ < C.α := C.index_lt χ₂ hχ₂
        rw [hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ₂) hidx, ← hd,
          (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).1]
      have hphi_y : C.phi ξ y = C.phi ξ μ₂ + C.index χ₂ := by
        rw [hy_eq, C.phi_add_small hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _) hχ₂]
      have hle_phi : C.phi ξ μ₁ ≤ C.phi ξ y :=
        C.phi_mono (hZ_ge μ₁ hμ₁Z) (hx_eq' ▸ hlt.le)
      have hA : C.leA 1 (C.phi ξ μ₁) (C.phi ξ y) :=
        (hHyp (C.phi ξ μ₁) (C.phi ξ y) hphi_μ₁_pos hle_phi (hZ_phi y hy) 1 (Or.inl rfl)).2
          (by rw [hμ₁_eq, hphi_y, hμ₂_κ_eq]; exact h_le1_κ)
      have hgA : C.leA 1 (g (C.phi ξ μ₁)) (g (C.phi ξ y)) :=
        hg.2 1 (Or.inl rfl) (C.phi ξ μ₁) ⟨μ₁, hμ₁Z, rfl⟩ (C.phi ξ y) ⟨y, hy, rfl⟩ hA
      have hg_phi_y : g (C.phi ξ y) = g (C.phi ξ μ₂) + C.index χ₂ := by
        rcases (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).2 with ⟨d, hd⟩
        rw [hphi_y, hd]
        exact hg.1.2.2 d (C.index χ₂) (C.index_lt χ₂ hχ₂)
          ⟨y, hy, by rw [hphi_y, hd]⟩ ⟨μ₂, hμ₂Z, hd⟩
      have hgle : g (C.phi ξ μ₁) ≤ g (C.phi ξ y) := C.leA_le 1 (Or.inl rfl) hgA
      have hglam : g (C.phi ξ y) ≤ lam := (hg_lt (C.phi ξ y) ⟨y, hy, rfl⟩).le
      have hR_κ : C.leR 1 (C.iota ξ (g (C.phi ξ μ₁))) (C.iota ξ (g (C.phi ξ μ₂)) + C.κ (C.index χ₂)) := by
        have h := (hHyp (g (C.phi ξ μ₁)) (g (C.phi ξ y)) hg_phi_μ₁_pos hgle hglam 1 (Or.inl rfl)).1 hgA
        rcases hg.1.2.1 (C.phi ξ μ₂) ⟨μ₂, hμ₂Z, rfl⟩
          (C.iota_phi_of_dvd hξ (hZ_ge μ₂ hμ₂Z) (dvd_mul_right _ _)).2 with ⟨d', hd'⟩
        rw [hg_phi_y, hd', C.iota_mul_add_eq_iota_add ξ d' (C.index χ₂) (C.index_lt χ₂ hχ₂), ← hd'] at h
        exact h
      rw [hg'1, hg'2, hχ₁0, add_zero]
      rcases h_g'μ₂_dvd with ⟨d₂, hd₂⟩
      have h_κ_to_χ : C.leR 1 (C.iota ξ (g (C.phi ξ μ₂)) + C.κ (C.index χ₂))
          (C.iota ξ (g (C.phi ξ μ₂)) + χ₂) := by
        rw [hd₂]
        have hidx_pos : 0 < C.κ (C.index χ₂) := by
          by_contra h0
          have heq : C.κ (C.index χ₂) = 0 := le_zero_iff.1 (not_lt.1 h0)
          have hi0 : C.index χ₂ = 0 := C.κ_strictMono.injective (heq.trans C.κ_zero.symm)
          exact hχ₂0 (C.index_eq_zero_iff χ₂ hχ₂ hi0)
        exact (C.rtsi_shift d₂ (C.κ (C.index χ₂)) χ₂ 1 (Or.inl rfl)
          hidx_pos (C.κ_index_le χ₂ hχ₂) hχ₂).2 (C.κ_index_leR1 χ₂ hχ₂)
      exact C.leR_trans 1 (Or.inl rfl) hR_κ h_κ_to_χ
  · -- Case 4: `χ₁ ≠ 0`
    have hχ₁_pos : 0 < χ₁ := pos_iff_ne_zero.2 hχ₁0
    have hq_eq : x / C.κ C.α = y / C.κ C.α := by
      rcases lt_trichotomy (x / C.κ C.α) (y / C.κ C.α) with hq | hq | hq
      · exfalso
        exact C.rtsi_no_cross_small (x / C.κ C.α) (y / C.κ C.α) χ₁ χ₂ k hk hq hχ₁_pos hχ₁ hχ₂
          (hx_eq ▸ hy_eq ▸ hxy)
      · exact hq
      · exfalso
        exact (C.κα_indecomp.add_lt_mul_of_lt hq hχ₂).not_ge (hx_eq ▸ hy_eq ▸ hlt.le |> fun h =>
          le_self_add.trans h)
    have hμ_eq : μ₁ = μ₂ := congrArg (C.κ C.α * ·) hq_eq
    have hχ_le : χ₁ ≤ χ₂ := by
      have := hlt.le
      rw [hx_eq, hy_eq, hμ_eq] at this
      exact (Ordinal.isNormal_add_right μ₂).strictMono.le_iff_le.1 this
    have hR_small : C.leR k χ₁ χ₂ := by
      have hxy' : C.leR k (C.κ C.α * (y / C.κ C.α) + χ₁) (C.κ C.α * (y / C.κ C.α) + χ₂) := by
        change C.leR k (μ₂ + χ₁) (μ₂ + χ₂)
        rwa [← hy_eq, ← hμ_eq, ← hx_eq]
      exact (C.rtsi_shift (y / C.κ C.α) χ₁ χ₂ k hk hχ₁_pos hχ_le hχ₂).1 hxy'
    rw [hg'1, hg'2, hμ_eq]
    rcases h_g'μ₂_dvd with ⟨d₂, hd₂⟩
    rw [hd₂]
    exact (C.rtsi_shift d₂ χ₁ χ₂ k hk hχ₁_pos hχ_le hχ₂).2 hR_small

/-- In `R_α`, `0` has no strict `≤^α_1`-successor (follows immediately from `leA1_iff_cover`
with `X = ∅`, `Y = {0}`). -/
theorem leA_pos_left {x y : O} (hlt : x < y) (hxy : C.leA 1 x y) : 0 < x := by
  by_contra h0
  have hx0 : x = 0 := le_zero_iff.1 (not_lt.1 h0)
  subst hx0
  have hcov := (C.leA1_iff_cover hlt).1 hxy ∅ {0} Set.finite_empty (Set.finite_singleton 0)
    (fun _ h => False.elim h)
    (fun z hz => by
      simp only [Set.mem_singleton_iff] at hz; subst hz
      simp [Ordinal.zero_div])
    (fun _ h => False.elim h)
    (fun z hz => by simp only [Set.mem_singleton_iff] at hz; subst hz; exact ⟨le_rfl, hlt⟩)
  rcases hcov with ⟨h, _, _, hlt0⟩
  exact not_lt_zero (hlt0 0 rfl)

/-- **Carlson (2016) Part II, Lemma 3.2, Part 2**:
Under `OrderRedHyp ξ lam` with `ι_ξ(lam) ∈ J_ξ`, any `ρ`-covering `h` of a locally
incompressible set `Z* ⊆ J_ξ` (containing `ι_ξ '' Z`, where `Z ⊆ [0, lam]` is `α`-closed
with `0 ∈ Z`) fixing `ν_ξ` and mapping `Z*` into `J_ξ ∩ ϕ_ξ⁻¹([0, lam])` induces an
`α`-covering `h'` of `Z` into `[0, lam]` defined by
`h'(σ + γ) = ϕ_ξ(h(ι_ξ(σ))) + γ` (for `α ∣ σ`, `γ < α`), satisfying
`h'(σ + γ) ≤ ϕ_ξ(h(ι_ξ(σ + γ)))`. -/
theorem lemma_3_2_part2 {ξ lam : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hHyp : C.OrderRedHyp ξ lam)
    {Z Zstar : Set O} (hZ_le : ∀ x ∈ Z, x ≤ lam) (hZ_α : IsClosed C.α Z) (h0Z : 0 ∈ Z)
    (hZstar_loc : C.LocIncomp Zstar)
    (hZstar_sub : C.iota ξ '' Z ⊆ Zstar)
    (hZstar_J : ∀ y ∈ Zstar, C.inJ ξ y)
    {h : O → O} (hh : IsCovering C.leR C.ρ Zstar h)
    (hh_ν : h (C.ν ξ) = C.ν ξ)
    (hh_J : ∀ y ∈ Zstar, C.inJ ξ (h y))
    (hh_phi : ∀ y ∈ Zstar, C.phi ξ (h y) ≤ lam) :
    ∃ h' : O → O,
      IsCovering C.leA C.α Z h' ∧
      (∀ x ∈ Z, h' x ≤ lam) ∧
      (∀ x ∈ Z, h' x ≤ C.phi ξ (h (C.iota ξ x))) ∧
      (∀ σ γ, C.α ∣ σ → γ < C.α → σ + γ ∈ Z →
        h' (σ + γ) = C.phi ξ (h (C.iota ξ σ)) + γ) := by
  have hνZstar : C.ν ξ ∈ Zstar := hZstar_sub ⟨0, h0Z, C.iota_zero ξ⟩
  -- Every `μ ∈ Zstar` divisible by `κ α` is mapped by `h` to a multiple of `κ α`
  have hh_dvd : ∀ μ ∈ Zstar, C.κ C.α ∣ μ → C.κ C.α ∣ h μ := by
    intro μ hμ hμd
    have h2 : C.leR 2 (C.ν ξ) μ := (C.ν_leR2_iff_dvd hξ (hZstar_J μ hμ)).2 hμd
    have h2' : C.leR 2 (C.ν ξ) (h μ) := by
      rw [← hh_ν]; exact hh.2 2 (Or.inr rfl) (C.ν ξ) hνZstar μ hμ h2
    exact (C.ν_leR2_iff_dvd hξ (hh_J μ hμ)).1 h2'
  let h' : O → O := fun x =>
    C.phi ξ (h (C.iota ξ (C.α * (x / C.α)))) + x % C.α
  have hh'_eq : ∀ σ γ, C.α ∣ σ → γ < C.α → σ + γ ∈ Z →
      h' (σ + γ) = C.phi ξ (h (C.iota ξ σ)) + γ := by
    intro σ γ hσ hγ _
    rcases hσ with ⟨q, rfl⟩
    simp only [h', mul_add_div_eq C.α_pos hγ, mul_add_mod_eq C.α_pos hγ]
  have hh'_dvd : ∀ x ∈ Z, C.α ∣ x → C.α ∣ h' x := by
    intro x hx hxd
    rcases hxd with ⟨q, rfl⟩
    have hq : h' (C.α * q) = C.phi ξ (h (C.iota ξ (C.α * q))) := by
      have := hh'_eq (C.α * q) 0 (dvd_mul_right _ _) C.α_pos (by simpa using hx)
      simpa using this
    rw [hq]
    have hi_mem : C.iota ξ (C.α * q) ∈ Zstar := hZstar_sub ⟨C.α * q, hx, rfl⟩
    have hi_dvd : C.κ C.α ∣ C.iota ξ (C.α * q) := C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)
    have hh_mem_dvd : C.κ C.α ∣ h (C.iota ξ (C.α * q)) := hh_dvd _ hi_mem hi_dvd
    have hh_ge : C.ν ξ ≤ h (C.iota ξ (C.α * q)) := C.inJbar_ge (C.inJ_to_bar (hh_J _ hi_mem))
    exact (C.iota_phi_of_dvd hξ hh_ge hh_mem_dvd).2
  have hh'_strict : StrictMonoOn h' Z := by
    intro x hx y hy hxy
    set σ₁ := C.α * (x / C.α)
    set γ₁ := x % C.α
    set σ₂ := C.α * (y / C.α)
    set γ₂ := y % C.α
    have hγ₁ : γ₁ < C.α := Ordinal.mod_lt x C.α_pos.ne'
    have hγ₂ : γ₂ < C.α := Ordinal.mod_lt y C.α_pos.ne'
    have hx_eq : x = σ₁ + γ₁ := (Ordinal.div_add_mod x C.α).symm
    have hy_eq : y = σ₂ + γ₂ := (Ordinal.div_add_mod y C.α).symm
    have hσ₁Z : σ₁ ∈ Z := hZ_α x hx
    have hσ₂Z : σ₂ ∈ Z := hZ_α y hy
    have h1 : h' x = C.phi ξ (h (C.iota ξ σ₁)) + γ₁ := by
      rw [hx_eq]; exact hh'_eq σ₁ γ₁ (dvd_mul_right _ _) hγ₁ (hx_eq ▸ hx)
    have h2 : h' y = C.phi ξ (h (C.iota ξ σ₂)) + γ₂ := by
      rw [hy_eq]; exact hh'_eq σ₂ γ₂ (dvd_mul_right _ _) hγ₂ (hy_eq ▸ hy)
    rw [h1, h2]
    have hσ₁_dvd : C.α ∣ C.phi ξ (h (C.iota ξ σ₁)) := by
      have hd := hh'_dvd σ₁ hσ₁Z (dvd_mul_right _ _)
      have heq := hh'_eq σ₁ 0 (dvd_mul_right _ _) C.α_pos (by simpa using hσ₁Z)
      simp only [add_zero] at heq
      exact heq ▸ hd
    have hσ₂_dvd : C.α ∣ C.phi ξ (h (C.iota ξ σ₂)) := by
      have hd := hh'_dvd σ₂ hσ₂Z (dvd_mul_right _ _)
      have heq := hh'_eq σ₂ 0 (dvd_mul_right _ _) C.α_pos (by simpa using hσ₂Z)
      simp only [add_zero] at heq
      exact heq ▸ hd
    rcases hσ₁_dvd with ⟨d₁, hd₁⟩
    rcases hσ₂_dvd with ⟨d₂, hd₂⟩
    rw [hd₁, hd₂, mul_add_lt_iff hγ₁ hγ₂]
    rw [hx_eq, hy_eq, mul_add_lt_iff hγ₁ hγ₂] at hxy
    rcases hxy with hq | ⟨hq, hr⟩
    · left
      have hσlt : σ₁ < σ₂ := (Ordinal.isNormal_mul_right C.α_pos).strictMono hq
      have hilt : C.iota ξ σ₁ < C.iota ξ σ₂ := C.iota_strictMono ξ hσlt
      have hhlt : h (C.iota ξ σ₁) < h (C.iota ξ σ₂) :=
        hh.1.1 (hZstar_sub ⟨σ₁, hσ₁Z, rfl⟩) (hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩) hilt
      have hh₁_ge := C.inJbar_ge (C.inJ_to_bar (hh_J _ (hZstar_sub ⟨σ₁, hσ₁Z, rfl⟩)))
      have hh₂_ge := C.inJbar_ge (C.inJ_to_bar (hh_J _ (hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩)))
      have hh₁_dvd := hh_dvd _ (hZstar_sub ⟨σ₁, hσ₁Z, rfl⟩) (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _))
      have hh₂_dvd := hh_dvd _ (hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩) (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _))
      have hphilt : C.phi ξ (h (C.iota ξ σ₁)) < C.phi ξ (h (C.iota ξ σ₂)) := by
        by_contra! hge
        have := (C.iota_strictMono ξ).monotone hge
        rw [(C.iota_phi_of_dvd hξ hh₁_ge hh₁_dvd).1,
            (C.iota_phi_of_dvd hξ hh₂_ge hh₂_dvd).1] at this
        exact hhlt.not_ge this
      rw [hd₁, hd₂] at hphilt
      exact (Ordinal.isNormal_mul_right C.α_pos).strictMono.lt_iff_lt.1 hphilt
    · right
      have hσeq : σ₁ = σ₂ := congrArg (C.α * ·) hq
      have hdeq : d₁ = d₂ := by
        have h12 : C.α * d₁ = C.α * d₂ := by rw [← hd₁, hσeq, hd₂]
        exact (Ordinal.isNormal_mul_right C.α_pos).strictMono.injective h12
      exact ⟨hdeq, hr⟩
  have hh'_embed : IsEmbed C.α Z h' := by
    refine ⟨hh'_strict, hh'_dvd, ?_⟩
    intro q r hr hqr hq
    have h0 := hh'_eq (C.α * q) 0 (dvd_mul_right _ _) C.α_pos (by simpa using hq)
    simp only [add_zero] at h0
    rw [hh'_eq (C.α * q) r (dvd_mul_right _ _) hr hqr, h0]
  -- Claim for Part 2: `h'(x) ≤ ϕ_ξ(h(ι_ξ(x)))`
  have hh'_claim : ∀ x ∈ Z, h' x ≤ C.phi ξ (h (C.iota ξ x)) := by
    intro x hx
    set σ := C.α * (x / C.α)
    set γ := x % C.α
    have hγ : γ < C.α := Ordinal.mod_lt x C.α_pos.ne'
    have hx_eq : x = σ + γ := (Ordinal.div_add_mod x C.α).symm
    have hσZ : σ ∈ Z := hZ_α x hx
    have h1 : h' x = C.phi ξ (h (C.iota ξ σ)) + γ := by
      rw [hx_eq]; exact hh'_eq σ γ (dvd_mul_right _ _) hγ (hx_eq ▸ hx)
    rw [h1]
    have hi_σ_mem : C.iota ξ σ ∈ Zstar := hZstar_sub ⟨σ, hσZ, rfl⟩
    have hi_x_mem : C.iota ξ x ∈ Zstar := hZstar_sub ⟨x, hx, rfl⟩
    have hi_σ_dvd : C.κ C.α ∣ C.iota ξ σ := C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)
    have hi_x_eq : C.iota ξ x = C.iota ξ σ + C.κ γ := by
      rw [hx_eq, C.iota_mul_add_eq_iota_add ξ (x / C.α) γ hγ]
    have hκγ_lt : C.κ γ < C.κ C.α := C.κ_strictMono hγ
    have hge_loc : h (C.iota ξ σ) + C.κ γ ≤ h (C.iota ξ x) := by
      have hloc := C.LocIncomp_cover_ge hZstar_loc hh hh_dvd
        (C.iota ξ σ) (C.κ γ) hi_σ_dvd hκγ_lt (hi_x_eq ▸ hi_x_mem) hi_σ_mem
      rwa [C.index_κ γ hγ, ← hi_x_eq] at hloc
    have hhσ_ge : C.ν ξ ≤ h (C.iota ξ σ) := C.inJbar_ge (C.inJ_to_bar (hh_J _ hi_σ_mem))
    have hhσ_dvd : C.κ C.α ∣ h (C.iota ξ σ) := hh_dvd _ hi_σ_mem hi_σ_dvd
    calc C.phi ξ (h (C.iota ξ σ)) + γ
        = C.phi ξ (h (C.iota ξ σ) + C.κ γ) := by
            rw [C.phi_add_small hξ hhσ_ge hhσ_dvd hκγ_lt, C.index_κ γ hγ]
      _ ≤ C.phi ξ (h (C.iota ξ x)) :=
            C.phi_mono (hhσ_ge.trans le_self_add) hge_loc
  have hh'_le : ∀ x ∈ Z, h' x ≤ lam := fun x hx =>
    (hh'_claim x hx).trans (hh_phi (C.iota ξ x) (hZstar_sub ⟨x, hx, rfl⟩))
  refine ⟨h', ⟨hh'_embed, ?_⟩, hh'_le, hh'_claim, hh'_eq⟩
  -- Check preservation of `leA k` for `k = 1, 2`
  intro k hk x hx y hy hxy
  rcases (C.leA_le k hk hxy).eq_or_lt with rfl | hlt
  · exact C.leA_refl k hk _
  have hxy1 : C.leA 1 x y := by rcases hk with rfl | rfl; exacts [hxy, C.leA_two_to_one hxy]
  have hx_pos : 0 < x := C.leA_pos_left hlt hxy1
  have hx_dvd : C.α ∣ x := C.leA_div_left hlt hxy1
  set σ₂ := C.α * (y / C.α)
  set γ₂ := y % C.α
  have hγ₂ : γ₂ < C.α := Ordinal.mod_lt y C.α_pos.ne'
  have hy_eq : y = σ₂ + γ₂ := (Ordinal.div_add_mod y C.α).symm
  have hσ₂Z : σ₂ ∈ Z := hZ_α y hy
  have hh'x : h' x = C.phi ξ (h (C.iota ξ x)) := by
    have := hh'_eq x 0 hx_dvd C.α_pos (by simpa using hx)
    simpa using this
  have hh'y : h' y = C.phi ξ (h (C.iota ξ σ₂)) + γ₂ := by
    rw [hy_eq]; exact hh'_eq σ₂ γ₂ (dvd_mul_right _ _) hγ₂ (hy_eq ▸ hy)
  have hh'x_pos : 1 ≤ h' x := by
    rw [Order.one_le_iff_pos]
    have h0_eq : h' 0 = 0 := by
      have := hh'_eq 0 0 (dvd_zero C.α) C.α_pos (by simpa using h0Z)
      simpa [C.iota_zero, hh_ν, C.phi_ν] using this
    rw [← h0_eq]
    exact hh'_strict h0Z hx hx_pos
  have hh'le : h' x ≤ h' y := hh'_strict.monotoneOn hx hy hlt.le
  have hh'y_lam : h' y ≤ lam := hh'_le y hy
  -- By `OrderRedHyp`, it suffices to show `C.leR k (C.iota ξ (h' x)) (C.iota ξ (h' y))`
  apply (hHyp (h' x) (h' y) hh'x_pos hh'le hh'y_lam k hk).2
  have hi_hx : C.iota ξ (h' x) = h (C.iota ξ x) := by
    rw [hh'x]
    have hmem := hZstar_sub ⟨x, hx, rfl⟩
    exact (C.iota_phi_of_dvd hξ (C.inJbar_ge (C.inJ_to_bar (hh_J _ hmem)))
      (hh_dvd _ hmem (C.iota_dvd_of_dvd hξ hx_dvd))).1
  have hi_hσ₂ : C.iota ξ (C.phi ξ (h (C.iota ξ σ₂))) = h (C.iota ξ σ₂) := by
    have hmem := hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩
    exact (C.iota_phi_of_dvd hξ (C.inJbar_ge (C.inJ_to_bar (hh_J _ hmem)))
      (hh_dvd _ hmem (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)))).1
  have hφσ₂_dvd : C.α ∣ C.phi ξ (h (C.iota ξ σ₂)) := by
    have hmem := hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩
    exact (C.iota_phi_of_dvd hξ (C.inJbar_ge (C.inJ_to_bar (hh_J _ hmem)))
      (hh_dvd _ hmem (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)))).2
  have hi_hy : C.iota ξ (h' y) = h (C.iota ξ σ₂) + C.κ γ₂ := by
    rcases hφσ₂_dvd with ⟨d, hd⟩
    rw [hh'y, hd, C.iota_mul_add_eq_iota_add ξ d γ₂ hγ₂, ← hd, hi_hσ₂]
  rw [hi_hx, hi_hy]
  have hR_orig : C.leR k (C.iota ξ x) (C.iota ξ y) :=
    (hHyp x y (Order.one_le_iff_pos.2 hx_pos) hlt.le (hZ_le y hy) k hk).1 hxy
  have hR_img : C.leR k (h (C.iota ξ x)) (h (C.iota ξ y)) :=
    hh.2 k hk (C.iota ξ x) (hZstar_sub ⟨x, hx, rfl⟩) (C.iota ξ y) (hZstar_sub ⟨y, hy, rfl⟩) hR_orig
  by_cases hγ₂0 : γ₂ = 0
  · -- Case 2: `γ₂ = 0`
    have hyσ₂ : y = σ₂ := by rw [hy_eq, hγ₂0, add_zero]
    rw [hγ₂0, C.κ_zero, add_zero, ← hyσ₂]
    exact hR_img
  · -- Case 1: `γ₂ ≠ 0`, so `k = 1`
    have hk1 : k = 1 := by
      rcases hk with rfl | rfl
      · rfl
      · exfalso
        rcases (C.leA_two_limit_mul hlt hxy).2 with ⟨q, _, hq⟩
        have hmod0 : γ₂ = 0 := dvd_iff_mod_eq_zero.1 ⟨q, hq⟩
        exact hγ₂0 hmod0
    subst hk1
    have hge_loc : h (C.iota ξ σ₂) + C.κ γ₂ ≤ h (C.iota ξ y) := by
      have hi_y_eq : C.iota ξ y = C.iota ξ σ₂ + C.κ γ₂ := by
        rw [hy_eq, C.iota_mul_add_eq_iota_add ξ (y / C.α) γ₂ hγ₂]
      have hloc := C.LocIncomp_cover_ge hZstar_loc hh hh_dvd
        (C.iota ξ σ₂) (C.κ γ₂) (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _)) (C.κ_strictMono hγ₂)
        (hi_y_eq ▸ hZstar_sub ⟨y, hy, rfl⟩) (hZstar_sub ⟨σ₂, hσ₂Z, rfl⟩)
      rwa [C.index_κ γ₂ hγ₂, ← hi_y_eq] at hloc
    have hle_left : h (C.iota ξ x) ≤ h (C.iota ξ σ₂) + C.κ γ₂ := by
      rw [← hi_hx, ← hi_hy]
      exact (C.iota_strictMono ξ).monotone hh'le
    exact C.leR_between_one hle_left hge_loc hR_img

/-- `ν_ξ ≤ ι_ξ(x)` for every `x`. -/
theorem ν_le_iota (ξ x : O) : C.ν ξ ≤ C.iota ξ x := by
  rw [← C.iota_zero]; exact (C.iota_strictMono ξ).monotone zero_le

/-- If `y ∈ J̄_ξ` and `ν_ξ ≤ x < y`, then `x ∈ J_ξ`. -/
theorem inJ_of_lt_inJbar {ξ x y : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hy : C.inJbar ξ y) (hx : C.ν ξ ≤ x) (hxy : x < y) : C.inJ ξ x := by
  by_cases htop : ((ξ + 1 : O) : WithTop O) = C.θ₂
  · exact (C.inJ_eq_bar_of_top htop).2 (C.inJbar_down hy hx hxy.le)
  · have hltθ : ((ξ + 1 : O) : WithTop O) < C.θ₂ := by
      rcases C.θ₂_shape with hinf | ⟨θ, _, _, hθ⟩
      · rw [hinf]; exact WithTop.coe_lt_top _
      · rw [hθ] at hξ htop ⊢
        have hξ' : ξ < θ + 1 := WithTop.coe_lt_coe.1 hξ
        have hne : ξ + 1 ≠ θ + 1 := fun heq => htop (by rw [heq])
        exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne (Order.add_one_le_of_lt hξ') hne)
    rw [C.inJ_of_succ_lt hltθ]
    exact ⟨hx, hxy.trans_le ((C.inJbar_of_succ_lt hltθ).1 hy).2⟩

/-- `ι_ξ(lam + 1) = ν_ξ + κ_α · (lam / α) + κ(lam % α + 1)`. -/
theorem iota_succ (ξ lam : O) :
    C.iota ξ (lam + 1) = C.ν ξ + C.κ C.α * (lam / C.α) + C.κ (lam % C.α + 1) := by
  have hmod : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
  have h1α : (1 : O) < C.α := (Order.one_le_iff_pos.2 C.ρ_pos).trans_lt C.ρ_lt_α
  have hmod1 : lam % C.α + 1 < C.α := C.α_indecomp.add_lt hmod h1α
  have hlam : lam + 1 = C.α * (lam / C.α) + (lam % C.α + 1) := by
    rw [← add_assoc, Ordinal.div_add_mod]
  rw [hlam, C.iota_mul_add ξ (lam / C.α) (lam % C.α + 1) hmod1]

/-- Any `y ∈ [ν_ξ, ι_ξ(lam + 1))` has `ϕ_ξ(y) ≤ lam`. -/
theorem phi_le_of_lt_iota_succ {ξ lam y : O}
    (hge : C.ν ξ ≤ y) (hlt : y < C.iota ξ (lam + 1)) :
    C.phi ξ y ≤ lam := by
  have hmod : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
  have hsub_lt : y - C.ν ξ < C.κ C.α * (lam / C.α) + C.κ (lam % C.α + 1) := by
    rw [C.iota_succ, add_assoc] at hlt
    rw [← (Ordinal.isNormal_add_right (C.ν ξ)).strictMono.lt_iff_lt,
      Ordinal.add_sub_cancel_of_le hge]
    exact hlt
  set s := y - C.ν ξ
  have hs_eq : s = C.κ C.α * (s / C.κ C.α) + s % C.κ C.α := (Ordinal.div_add_mod s (C.κ C.α)).symm
  have hrem_lt : s % C.κ C.α < C.κ C.α := Ordinal.mod_lt s C.κα_pos.ne'
  have hκ1_lt : C.κ (lam % C.α + 1) < C.κ C.α :=
    C.κ_strictMono (C.α_indecomp.add_lt hmod (by
      have : (1 : O) ≤ C.ρ := Order.one_le_iff_pos.2 C.ρ_pos
      exact this.trans_lt C.ρ_lt_α))
  rw [hs_eq, mul_add_lt_iff hrem_lt hκ1_lt] at hsub_lt
  unfold phi
  rcases hsub_lt with hq | ⟨hq, hr⟩
  · have hidx : C.index (s % C.κ C.α) < C.α := C.index_lt _ hrem_lt
    have hlt1 : C.α * (s / C.κ C.α) + C.index (s % C.κ C.α) < C.α * (lam / C.α) :=
      C.α_indecomp.add_lt_mul_of_lt hq hidx
    exact hlt1.le.trans (Ordinal.mul_div_le lam C.α)
  · rw [hq]
    have hidx_lt : C.index (s % C.κ C.α) < lam % C.α + 1 := by
      have hκle : C.κ (C.index (s % C.κ C.α)) ≤ s % C.κ C.α := C.κ_index_le _ hrem_lt
      exact C.κ_strictMono.lt_iff_lt.1 (hκle.trans_lt hr)
    have hidx_le : C.index (s % C.κ C.α) ≤ lam % C.α := Order.lt_add_one_iff.1 hidx_lt
    calc C.α * (lam / C.α) + C.index (s % C.κ C.α)
        ≤ C.α * (lam / C.α) + lam % C.α := add_le_add_right hidx_le _
      _ = lam := Ordinal.div_add_mod lam C.α

/-- Closure of a set `S` under rounding down to multiples of `κ α`. -/
def kaClosure (S : Set O) : Set O :=
  S ∪ (fun x => C.κ C.α * (x / C.κ C.α)) '' S

theorem kaClosure_finite {S : Set O} (hS : S.Finite) : (C.kaClosure S).Finite :=
  hS.union (hS.image _)

theorem subset_kaClosure (S : Set O) : S ⊆ C.kaClosure S :=
  Set.subset_union_left

theorem kaClosure_closed_κα (S : Set O) : IsClosed (C.κ C.α) (C.kaClosure S) := by
  intro x hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨x, hx, rfl⟩
  · have hdiv : C.κ C.α * (y / C.κ C.α) / C.κ C.α = y / C.κ C.α := by
      simpa using mul_add_div_eq C.κα_pos C.κα_pos (δ := y / C.κ C.α)
    rw [hdiv]
    exact Or.inr ⟨y, hy, rfl⟩

theorem kaClosure_closed_ρ {S : Set O} (hS : IsClosed C.ρ S) : IsClosed C.ρ (C.kaClosure S) := by
  intro x hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact Or.inl (hS x hx)
  · dsimp only
    have hdvd : C.ρ ∣ C.κ C.α * (y / C.κ C.α) := dvd_mul_of_dvd_left C.ρ_dvd_κα _
    rcases hdvd with ⟨q, hq⟩
    rw [hq]
    have hdiv : C.ρ * q / C.ρ = q := by simpa using mul_add_div_eq C.ρ_pos C.ρ_pos (δ := q)
    rw [hdiv, ← hq]
    exact Or.inr ⟨y, hy, rfl⟩

theorem kaClosure_lt {S : Set O} {b : O} (hS : ∀ x ∈ S, x < b) :
    ∀ x ∈ C.kaClosure S, x < b := by
  intro x hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact hS x hx
  · exact (Ordinal.mul_div_le y (C.κ C.α)).trans_lt (hS y hy)

theorem kaClosure_ge {S : Set O} {a : O} (ha : C.κ C.α ∣ a) (hS : ∀ x ∈ S, a ≤ x) :
    ∀ x ∈ C.kaClosure S, a ≤ x := by
  intro x hx
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact hS x hx
  · rcases ha with ⟨qa, rfl⟩
    exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 (hS y hy)) _

/-- **Carlson (2016) Part II, Lemma 3.2, Part 3**:
Under `OrderRedHyp ξ lam` with `lam ∈ dom(ι_ξ)` and `1 ≤ lam' ≤ lam`:
`lam' ≤^α_1 lam + 1 ↔ (lam + 1 ∈ dom(ι_ξ) ∧ ι_ξ(lam') ≤^ρ_1 ι_ξ(lam + 1))`. -/
theorem lemma_3_2_part3 {ξ lam lam' : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlam : C.domIota ξ lam) (hHyp : C.OrderRedHyp ξ lam)
    (h1 : 1 ≤ lam') (hle : lam' ≤ lam) :
    C.leA 1 lam' (lam + 1) ↔
      (C.domIota ξ (lam + 1) ∧ C.leR 1 (C.iota ξ lam') (C.iota ξ (lam + 1))) := by
  have hlam'_lt : lam' < lam + 1 := Order.lt_add_one_iff.2 hle
  have hi_lt : C.iota ξ lam' < C.iota ξ (lam + 1) := C.iota_strictMono ξ hlam'_lt
  constructor
  · -- `(⇒)` Assume `lam' ≤^α_1 lam + 1`
    intro hA1
    have hlam'_pos : 0 < lam' := Order.one_le_iff_pos.1 h1
    have hlam'_dvd : C.α ∣ lam' := C.leA_div_left hlam'_lt hA1
    have hi_lam'_dvd : C.κ C.α ∣ C.iota ξ lam' := C.iota_dvd_of_dvd hξ hlam'_dvd
    have hlam'_leA1_lam : C.leA 1 lam' lam :=
      C.leA_between_one hle (Order.le_succ lam) hA1
    -- Claim for `(⇒)`: finite `ρ`-closed & `κ_α`-closed `X ⊆ ι_ξ(lam')`, `Y ⊆ [ι_ξ(lam'), τ)`
    -- admit a `ρ`-covering of `X ∪ Y` into `ι_ξ(lam')` fixing `X` and embedding into `R_{κ α}`.
    have hClaim : ∀ (X Y : Set O), X.Finite → Y.Finite →
        IsClosed C.ρ X → IsClosed C.ρ Y →
        IsClosed (C.κ C.α) X → IsClosed (C.κ C.α) Y →
        (∀ x ∈ X, x < C.iota ξ lam') →
        (∀ y ∈ Y, C.iota ξ lam' ≤ y ∧ y < C.iota ξ (lam + 1)) →
        ∃ f : O → O, IsCovering C.leR C.ρ (X ∪ Y) f ∧
          IsEmbed (C.κ C.α) (X ∪ Y) f ∧
          (∀ x ∈ X, f x = x) ∧ (∀ y ∈ Y, f y < C.iota ξ lam') := by
      intro X Y hXfin hYfin hXρ hYρ hXκα hYκα hXlt hYint
      let X₀ : Set O := {C.ν ξ} ∪ {μ ∈ X | ∃ μ' ∈ Y, C.leR 2 μ μ'}
      have hX₀_ge : ∀ μ ∈ X₀, C.ν ξ ≤ μ := by
        intro μ hμ
        rcases hμ with rfl | ⟨_, μ', hμ'Y, h2⟩
        · exact le_rfl
        · by_contra! hlt_ν
          have hμ'_inJbar : C.inJbar ξ μ' := by
            have hmod : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
            have hμ'_ge : C.ν ξ ≤ μ' := (C.ν_le_iota ξ lam').trans (hYint μ' hμ'Y).1
            have hμ'_lt : μ' < C.ν ξ + C.κ C.α * (lam / C.α) + C.κ (lam % C.α + 1) := by
              rw [← C.iota_succ]; exact (hYint μ' hμ'Y).2
            by_cases hle_lam : μ' ≤ C.iota ξ lam
            · exact C.inJbar_down hlam hμ'_ge hle_lam
            · push Not at hle_lam
              -- `C.iota ξ lam < μ' < C.ν ξ + C.κ C.α * (lam / C.α) + C.κ (lam % C.α + 1)`
              set base := C.ν ξ + C.κ C.α * (lam / C.α)
              have hbase_le : base ≤ μ' := le_self_add.trans hle_lam.le
              have hχ_lt : μ' - base < C.κ (lam % C.α + 1) := by
                rw [← (Ordinal.isNormal_add_right base).strictMono.lt_iff_lt,
                  Ordinal.add_sub_cancel_of_le hbase_le]
                exact hμ'_lt
              have hblock := C.Jbar_block_closure hξ hmod hlam (μ' - base) hχ_lt
              rwa [Ordinal.add_sub_cancel_of_le hbase_le] at hblock
          exact C.leR2_Jbar_lower_bound hξ hμ'_inJbar h2 hlt_ν
      have hX₀_dvd : ∀ μ ∈ X₀, C.κ C.α ∣ μ := by
        intro μ hμ
        rcases hμ with rfl | ⟨hμX, μ', hμ'Y, h2⟩
        · exact C.ν_dvd ξ hξ
        · by_contra hndvd
          have hrem_pos : 0 < μ % C.κ C.α := pos_iff_ne_zero.2 fun h0 =>
            hndvd (dvd_iff_mod_eq_zero.2 h0)
          have hrem_lt : μ % C.κ C.α < C.κ C.α := Ordinal.mod_lt μ C.κα_pos.ne'
          have hμ_lt : μ < C.iota ξ lam' := hXlt μ hμX
          have hq_lt : μ / C.κ C.α < C.iota ξ lam' / C.κ C.α := by
            rcases hi_lam'_dvd with ⟨d', hd'⟩
            have hdiv' : C.iota ξ lam' / C.κ C.α = d' := by
              rw [hd']; simpa using mul_add_div_eq C.κα_pos C.κα_pos (δ := d')
            rw [hdiv']
            exact (Ordinal.lt_mul_iff_div_lt C.κα_pos.ne').1 (hd' ▸ hμ_lt)
          have hq_le' : C.iota ξ lam' / C.κ C.α ≤ μ' / C.κ C.α :=
            (Ordinal.mul_le_iff_le_div C.κα_pos.ne').1
              ((Ordinal.mul_div_le (C.iota ξ lam') (C.κ C.α)).trans (hYint μ' hμ'Y).1)
          have hμ_eq : μ = C.κ C.α * (μ / C.κ C.α) + μ % C.κ C.α :=
            (Ordinal.div_add_mod μ (C.κ C.α)).symm
          have hμ'_eq : μ' = C.κ C.α * (μ' / C.κ C.α) + μ' % C.κ C.α :=
            (Ordinal.div_add_mod μ' (C.κ C.α)).symm
          exact C.rtsi_no_cross_small (μ / C.κ C.α) (μ' / C.κ C.α)
            (μ % C.κ C.α) (μ' % C.κ C.α) 2 (Or.inr rfl)
            (hq_lt.trans_le hq_le') hrem_pos hrem_lt (Ordinal.mod_lt μ' C.κα_pos.ne')
            (hμ_eq ▸ hμ'_eq ▸ h2)
      have hX₀_closed_κα : IsClosed (C.κ C.α) X₀ := IsClosed.of_dvd C.κα_pos hX₀_dvd
      have hX₀_lt : ∀ μ ∈ X₀, μ < C.iota ξ lam' := by
        intro μ hμ
        rcases hμ with rfl | ⟨hμX, _⟩
        · rw [← C.iota_zero]; exact C.iota_strictMono ξ hlam'_pos
        · exact hXlt μ hμX
      -- Build `A_X := C.phi ξ '' (X ∩ {x | C.ν ξ ≤ x}) ∪ {0}` and `A_Y := C.phi ξ '' Y`
      let X_ge : Set O := {x ∈ X | C.ν ξ ≤ x}
      have hX_ge_κα : IsClosed (C.κ C.α) X_ge := by
        intro x hx
        refine ⟨hXκα x hx.1, ?_⟩
        rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
        have hle2 : C.κ C.α * qν ≤ x := hqν ▸ hx.2
        rw [hqν]
        exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle2) _
      let A_X : Set O := {0} ∪ C.phi ξ '' X_ge
      let A_Y : Set O := C.phi ξ '' Y
      have hAX_fin : A_X.Finite :=
        (Set.finite_singleton 0).union ((hXfin.subset (fun _ h => h.1)).image _)
      have hAY_fin : A_Y.Finite := hYfin.image _
      have hAX_α : IsClosed C.α A_X := by
        intro z hz
        rcases hz with rfl | ⟨x, hx, rfl⟩
        · simp [Ordinal.zero_div]; exact Or.inl rfl
        · exact Or.inr (C.isClosed_image_phi hξ (fun u hu => hu.2) hX_ge_κα _ ⟨x, hx, rfl⟩)
      have hAY_α : IsClosed C.α A_Y :=
        C.isClosed_image_phi hξ (fun y hy => (C.ν_le_iota ξ lam').trans (hYint y hy).1) hYκα
      have hAX_lt : ∀ z ∈ A_X, z < lam' := by
        intro z hz
        rcases hz with rfl | ⟨x, hx, rfl⟩
        · exact hlam'_pos
        · by_contra! hge
          have h1' : C.iota ξ lam' ≤ x := by
            have hle_i := (C.iota_strictMono ξ).monotone hge
            have hle_x : C.iota ξ (C.phi ξ x) ≤ x := by
              set μ := C.κ C.α * (x / C.κ C.α)
              set χ := x % C.κ C.α
              have hχ : χ < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
              have hμ_ge : C.ν ξ ≤ μ := (hX_ge_κα x hx).2
              have hphi_eq : C.phi ξ x = C.phi ξ μ + C.index χ := by
                have hx_eq : x = μ + χ := (Ordinal.div_add_mod x (C.κ C.α)).symm
                rw [hx_eq, C.phi_add_small hξ hμ_ge (dvd_mul_right _ _) hχ]
              rcases (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).2 with ⟨d, hd⟩
              rw [hphi_eq, hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ) (C.index_lt χ hχ),
                ← hd, (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).1]
              calc μ + C.κ (C.index χ) ≤ μ + χ := add_le_add_right (C.κ_index_le χ hχ) _
                _ = x := Ordinal.div_add_mod x (C.κ C.α)
            exact hle_i.trans hle_x
          exact (hXlt x hx.1).not_ge h1'
      have hAY_int : ∀ z ∈ A_Y, lam' ≤ z ∧ z < lam + 1 := by
        intro z hz
        rcases hz with ⟨y, hy, rfl⟩
        have hy_ge : C.ν ξ ≤ y := (C.ν_le_iota ξ lam').trans (hYint y hy).1
        refine ⟨?_, Order.lt_add_one_iff.2 (C.phi_le_of_lt_iota_succ hy_ge (hYint y hy).2)⟩
        have := C.phi_mono (C.ν_le_iota ξ lam') (hYint y hy).1
        rwa [C.phi_iota] at this
      -- Apply `lam' ≤^α_1 lam + 1` to get `g` covering `A_X ∪ A_Y` into `lam'` fixing `A_X`
      rcases (C.leA1_iff_cover hlam'_lt).1 hA1 A_X A_Y hAX_fin hAY_fin hAX_α hAY_α hAX_lt hAY_int with
        ⟨g, hg_cov, hg_fix, hg_lt⟩
      -- Restrict `g` to `C.phi ξ '' (X₀ ∪ Y)` and apply `lemma_3_2_part1`
      have hsub_AX : C.phi ξ '' (X₀ ∪ Y) ⊆ A_X ∪ A_Y := by
        intro z hz
        rcases hz with ⟨u, hu | hu, rfl⟩
        · left
          rcases hu with rfl | ⟨hX, hw⟩
          · rw [C.phi_ν]; exact Or.inl rfl
          · exact Or.inr ⟨u, ⟨hX, hX₀_ge u (Or.inr ⟨hX, hw⟩)⟩, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩
      have hZ_ge : ∀ x ∈ X₀ ∪ Y, C.ν ξ ≤ x := by
        intro x hx
        rcases hx with hx | hx
        · exact hX₀_ge x hx
        · exact (C.ν_le_iota ξ lam').trans (hYint x hx).1
      have hZ_phi : ∀ x ∈ X₀ ∪ Y, C.phi ξ x ≤ lam := by
        intro x hx
        have hlt_succ : x < C.iota ξ (lam + 1) := by
          rcases hx with hx | hx
          · exact (hX₀_lt x hx).trans hi_lt
          · exact (hYint x hx).2
        exact C.phi_le_of_lt_iota_succ (hZ_ge x hx) hlt_succ
      have hZ_κα : IsClosed (C.κ C.α) (X₀ ∪ Y) := hX₀_closed_κα.union hYκα
      have hνZ : C.ν ξ ∈ X₀ ∪ Y := Or.inl (Or.inl rfl)
      have hg0 : g 0 = 0 := hg_fix 0 (Or.inl rfl)
      have hg_lt_lam : ∀ z ∈ C.phi ξ '' (X₀ ∪ Y), g z < lam := by
        intro z hz
        rcases hsub_AX hz with hz' | hz'
        · rw [hg_fix z hz']; exact (hAX_lt z hz').trans_le hle
        · exact (hg_lt z hz').trans_le hle
      rcases C.lemma_3_2_part1 hξ hlam hHyp hZ_ge hZ_phi hZ_κα hνZ
          (hg_cov.mono hsub_AX) hg0 hg_lt_lam with
        ⟨g', hg'_cov, hg'_embed, _, hg'_eq⟩
      -- Show `g'` fixes `X₀`, maps `Y` into `< ι_ξ(lam')`, and maps `Y` above `X`
      have hg'_fix_X₀ : ∀ μ ∈ X₀, g' μ = μ := by
        intro μ hμ
        have heq := hg'_eq μ 0 (hX₀_dvd μ hμ) C.κα_pos (by simpa using (Or.inl hμ : μ ∈ X₀ ∪ Y))
        simp only [add_zero] at heq
        rw [heq]
        have hphi_mem : C.phi ξ μ ∈ A_X := by
          rcases hμ with rfl | ⟨hμX, hμw⟩
          · rw [C.phi_ν]; exact Or.inl rfl
          · exact Or.inr ⟨μ, ⟨hμX, hX₀_ge μ (Or.inr ⟨hμX, hμw⟩)⟩, rfl⟩
        rw [hg_fix (C.phi ξ μ) hphi_mem]
        exact (C.iota_phi_of_dvd hξ (hX₀_ge μ hμ) (hX₀_dvd μ hμ)).1
      have hg'_Y_lt : ∀ y ∈ Y, g' y < C.iota ξ lam' := by
        intro y hy
        set μ := C.κ C.α * (y / C.κ C.α)
        set χ := y % C.κ C.α
        have hχ : χ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
        have hy_eq : y = μ + χ := (Ordinal.div_add_mod y (C.κ C.α)).symm
        have hμY : μ ∈ Y := hYκα y hy
        have heq : g' y = C.iota ξ (g (C.phi ξ μ)) + χ := by
          rw [hy_eq]; exact hg'_eq μ χ (dvd_mul_right _ _) hχ (Or.inr (hy_eq ▸ hy))
        rw [heq]
        have hg_lt' : g (C.phi ξ μ) < lam' := hg_lt (C.phi ξ μ) ⟨μ, hμY, rfl⟩
        have hμ_dvd : C.α ∣ C.phi ξ μ :=
          (C.iota_phi_of_dvd hξ (hZ_ge μ (Or.inr hμY)) (dvd_mul_right _ _)).2
        have hg_dvd : C.α ∣ g (C.phi ξ μ) :=
          hg_cov.1.2.1 (C.phi ξ μ) (Or.inr ⟨μ, hμY, rfl⟩) hμ_dvd
        have hi_g_dvd : C.κ C.α ∣ C.iota ξ (g (C.phi ξ μ)) := C.iota_dvd_of_dvd hξ hg_dvd
        rcases hi_g_dvd with ⟨dg, hdg⟩
        rcases hi_lam'_dvd with ⟨d', hd'⟩
        have hilt : C.iota ξ (g (C.phi ξ μ)) < C.iota ξ lam' := C.iota_strictMono ξ hg_lt'
        rw [hdg, hd'] at hilt ⊢
        have hqlt : dg < d' := (Ordinal.isNormal_mul_right C.κα_pos).strictMono.lt_iff_lt.1 hilt
        exact C.κα_indecomp.add_lt_mul_of_lt hqlt hχ
      have hg'_Y_gt_X : ∀ x ∈ X, ∀ y ∈ Y, x < g' y := by
        intro x hx y hy
        by_cases hxν : x < C.ν ξ
        · have hν_le : C.ν ξ ≤ g' y := by
            rw [← hg'_fix_X₀ (C.ν ξ) (Or.inl rfl)]
            have hν_lt_y : C.ν ξ < y :=
              (by rw [← C.iota_zero]; exact C.iota_strictMono ξ hlam'_pos : C.ν ξ < C.iota ξ lam').trans_le
                (hYint y hy).1
            exact (hg'_cov.1.1 (Or.inl (Or.inl rfl)) (Or.inr hy) hν_lt_y).le
          exact hxν.trans_le hν_le
        · push Not at hxν
          set μ := C.κ C.α * (y / C.κ C.α)
          set χ := y % C.κ C.α
          have hχ : χ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
          have hy_eq : y = μ + χ := (Ordinal.div_add_mod y (C.κ C.α)).symm
          have hμY : μ ∈ Y := hYκα y hy
          have heq : g' y = C.iota ξ (g (C.phi ξ μ)) + χ := by
            rw [hy_eq]; exact hg'_eq μ χ (dvd_mul_right _ _) hχ (Or.inr (hy_eq ▸ hy))
          have hphi_lt : C.phi ξ x < g (C.phi ξ μ) := by
            have hx_mem : C.phi ξ x ∈ A_X := Or.inr ⟨x, ⟨hx, hxν⟩, rfl⟩
            have hμ_mem : C.phi ξ μ ∈ A_Y := ⟨μ, hμY, rfl⟩
            have hlt_A : C.phi ξ x < C.phi ξ μ :=
              (hAX_lt _ hx_mem).trans_le (hAY_int _ hμ_mem).1
            rw [← hg_fix (C.phi ξ x) hx_mem]
            exact hg_cov.1.1 (Or.inl hx_mem) (Or.inr hμ_mem) hlt_A
          have hx_lt_i : x < C.iota ξ (g (C.phi ξ μ)) := by
            by_contra! hge
            exact hphi_lt.not_ge (by
              have := C.phi_mono (by rw [← C.iota_zero]; exact (C.iota_strictMono ξ).monotone zero_le) hge
              rwa [C.phi_iota] at this)
          exact hx_lt_i.trans_le (heq ▸ le_self_add)
      -- Extend `g'` from `X₀ ∪ Y` to `X ∪ Y` via `cover_extend_R`
      have hX₀_sub : X₀ ⊆ X ∪ {C.ν ξ} := by
        intro μ hμ; rcases hμ with rfl | ⟨hμX, _⟩; exacts [Or.inr rfl, Or.inl hμX]
      rcases C.cover_extend_R hX₀_sub (fun x hx h2 => Or.inr ⟨hx, h2⟩) hXlt
          hg'_cov hg'_fix_X₀ hg'_Y_gt_X hg'_Y_lt with
        ⟨f, hf_cov, hf_fix, hf_Y⟩
      -- Show `f` is still an `IsEmbed (C.κ C.α)` on `X ∪ Y`
      have hf_embed : IsEmbed (C.κ C.α) (X ∪ Y) f := by
        refine ⟨hf_cov.1.1, ?_, ?_⟩
        · intro x hx hdvd
          rcases hx with hx | hx
          · rw [hf_fix x hx]; exact hdvd
          · rw [hf_Y x hx]; exact hg'_embed.2.1 x (Or.inr hx) hdvd
        · intro q r hr hqr hq
          rcases hqr with hqr | hqr
          · have hqX : C.κ C.α * q ∈ X := by
              have h := hXκα _ hqr; rwa [mul_add_div_eq C.κα_pos hr] at h
            rw [hf_fix _ hqr, hf_fix _ hqX]
          · have hqY : C.κ C.α * q ∈ Y := by
              have h := hYκα _ hqr; rwa [mul_add_div_eq C.κα_pos hr] at h
            rw [hf_Y _ hqr, hf_Y _ hqY]
            exact hg'_embed.2.2 q r hr (Or.inr hqr) (Or.inr hqY)
      exact ⟨f, hf_cov, hf_embed, hf_fix, fun y hy => hf_Y y hy ▸ hg'_Y_lt y hy⟩
    -- First deduce `ι_ξ(lam') ≤^ρ_1 ι_ξ(lam + 1)` from `hClaim` via `kaClosure`
    have hR1 : C.leR 1 (C.iota ξ lam') (C.iota ξ (lam + 1)) := by
      rw [C.leR1_iff_cover hi_lt]
      intro X Y hXfin hYfin hXρ hYρ hXlt hYint
      rcases hClaim (C.kaClosure X) (C.kaClosure Y)
          (C.kaClosure_finite hXfin) (C.kaClosure_finite hYfin)
          (C.kaClosure_closed_ρ hXρ) (C.kaClosure_closed_ρ hYρ)
          (C.kaClosure_closed_κα X) (C.kaClosure_closed_κα Y)
          (C.kaClosure_lt hXlt)
          (fun y hy => ⟨C.kaClosure_ge hi_lam'_dvd (fun u hu => (hYint u hu).1) y hy,
            C.kaClosure_lt (fun u hu => (hYint u hu).2) y hy⟩) with
        ⟨f, hf_cov, _, hf_fix, hf_lt⟩
      exact ⟨f, hf_cov.mono (Set.union_subset_union (C.subset_kaClosure X) (C.subset_kaClosure Y)),
        fun x hx => hf_fix x (C.subset_kaClosure X hx),
        fun y hy => hf_lt y (C.subset_kaClosure Y hy)⟩
    refine ⟨?_, hR1⟩
    -- Now prove `domIota ξ (lam + 1)`, i.e. `inJbar ξ (C.iota ξ (lam + 1))`
    by_cases htop : ((ξ + 1 : O) : WithTop O) = C.θ₂
    · exact C.inJbar_of_leR1_top htop (C.domIota_down hlam hle) hR1
    · have hltθ : ((ξ + 1 : O) : WithTop O) < C.θ₂ := by
        rcases C.θ₂_shape with hinf | ⟨θ, _, _, hθ⟩
        · rw [hinf]; exact WithTop.coe_lt_top _
        · rw [hθ] at hξ htop ⊢
          have hξ' : ξ < θ + 1 := WithTop.coe_lt_coe.1 hξ
          have hne : ξ + 1 ≠ θ + 1 := fun heq => htop (by rw [heq])
          exact WithTop.coe_lt_coe.2 (lt_of_le_of_ne (Order.add_one_le_of_lt hξ') hne)
      by_contra hnot
      have hν_lt_τ : C.ν (ξ + 1) < C.iota ξ (lam + 1) := by
        rw [domIota, C.inJbar_of_succ_lt hltθ] at hnot
        push Not at hnot
        exact hnot (C.ν_le_iota ξ (lam + 1))
      have hν_lt_succ : C.ν ξ < C.ν (ξ + 1) := C.ν_strictMono hξ hltθ (Order.lt_succ ξ)
      -- Show `ν_ξ ≤^ρ_2 ν_{ξ+1}` to contradict `ν_not_leR2_succ`
      have hdown : C.leR2_down (C.ν ξ) (C.ν (ξ + 1)) := by
        rw [C.leR2_down_iff hν_lt_succ]
        intro X Y hXfin hYfin hXρ hYρ hXlt hYint
        let X' : Set O := C.kaClosure X
        let Y' : Set O := {C.ν ξ} ∪ C.kaClosure Y
        have hY'fin : Y'.Finite := (Set.finite_singleton _).union (C.kaClosure_finite hYfin)
        have hY'ρ : IsClosed C.ρ Y' :=
          (IsClosed.of_dvd C.ρ_pos (fun z hz => by
            simp only [Set.mem_singleton_iff] at hz; subst hz
            exact dvd_trans C.ρ_dvd_κα (C.ν_dvd ξ hξ))).union (C.kaClosure_closed_ρ hYρ)
        have hY'κα : IsClosed (C.κ C.α) Y' :=
          (IsClosed.of_dvd C.κα_pos (fun z hz => by
            simp only [Set.mem_singleton_iff] at hz; subst hz; exact C.ν_dvd ξ hξ)).union
            (C.kaClosure_closed_κα Y)
        have hY'int : ∀ y ∈ Y', C.ν ξ ≤ y ∧ y < C.ν (ξ + 1) := by
          intro y hy
          rcases hy with rfl | hy
          · exact ⟨le_rfl, hν_lt_succ⟩
          · exact ⟨C.kaClosure_ge (C.ν_dvd ξ hξ) (fun u hu => (hYint u hu).1) y hy,
              C.kaClosure_lt (fun u hu => (hYint u hu).2) y hy⟩
        let Y₁ : Set O := {y ∈ Y' | y < C.iota ξ lam'}
        let Y₂ : Set O := {y ∈ Y' | C.iota ξ lam' ≤ y}
        have hY₁_sub : Y₁ ⊆ Y' := fun _ h => h.1
        have hY₂_sub : Y₂ ⊆ Y' := fun _ h => h.1
        have hY₁_ρ : IsClosed C.ρ Y₁ := fun y hy =>
          ⟨hY'ρ y hy.1, (Ordinal.mul_div_le y C.ρ).trans_lt hy.2⟩
        have hY₁_κα : IsClosed (C.κ C.α) Y₁ := fun y hy =>
          ⟨hY'κα y hy.1, (Ordinal.mul_div_le y (C.κ C.α)).trans_lt hy.2⟩
        have hY₂_ρ : IsClosed C.ρ Y₂ := fun y hy =>
          ⟨hY'ρ y hy.1, by
            rcases dvd_trans C.ρ_dvd_κα hi_lam'_dvd with ⟨q, hq⟩
            have hle2 : C.ρ * q ≤ y := hq ▸ hy.2
            rw [hq]
            exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 hle2) _⟩
        have hY₂_κα : IsClosed (C.κ C.α) Y₂ := fun y hy =>
          ⟨hY'κα y hy.1, by
            rcases hi_lam'_dvd with ⟨q, hq⟩
            have hle2 : C.κ C.α * q ≤ y := hq ▸ hy.2
            rw [hq]
            exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle2) _⟩
        have hlam'_le_ν1 : C.iota ξ lam' ≤ C.ν (ξ + 1) :=
          ((C.inJbar_of_succ_lt hltθ).1 (C.domIota_down hlam hle)).2
        have hν1_dvd : C.κ C.α ∣ C.ν (ξ + 1) := C.ν_dvd (ξ + 1) hltθ
        have hX₁_lt : ∀ x ∈ X' ∪ Y₁, x < C.iota ξ lam' := by
          intro x hx
          rcases hx with hx | hx
          · exact (C.kaClosure_lt hXlt x hx).trans (by
              rw [← C.iota_zero]; exact C.iota_strictMono ξ hlam'_pos)
          · exact hx.2
        have hY₂'_int : ∀ y ∈ Y₂ ∪ {C.ν (ξ + 1)},
            C.iota ξ lam' ≤ y ∧ y < C.iota ξ (lam + 1) := by
          intro y hy
          rcases hy with hy | rfl
          · exact ⟨hy.2, (hY'int y hy.1).2.trans hν_lt_τ⟩
          · exact ⟨hlam'_le_ν1, hν_lt_τ⟩
        rcases hClaim (X' ∪ Y₁) (Y₂ ∪ {C.ν (ξ + 1)})
            ((C.kaClosure_finite hXfin).union (hY'fin.subset hY₁_sub))
            ((hY'fin.subset hY₂_sub).union (Set.finite_singleton _))
            ((C.kaClosure_closed_ρ hXρ).union hY₁_ρ)
            (hY₂_ρ.union (IsClosed.of_dvd C.ρ_pos (fun z hz => by
              simp only [Set.mem_singleton_iff] at hz; subst hz
              exact dvd_trans C.ρ_dvd_κα hν1_dvd)))
            ((C.kaClosure_closed_κα X).union hY₁_κα)
            (hY₂_κα.union (IsClosed.of_dvd C.κα_pos (fun z hz => by
              simp only [Set.mem_singleton_iff] at hz; subst hz; exact hν1_dvd)))
            hX₁_lt hY₂'_int with
          ⟨h₁, hh₁_cov, hh₁_embed, hh₁_fix, hh₁_lt⟩
        have hν_in_Y₁ : C.ν ξ ∈ Y₁ := ⟨Or.inl rfl, by
          rw [← C.iota_zero]; exact C.iota_strictMono ξ hlam'_pos⟩
        have hh₁_ν : h₁ (C.ν ξ) = C.ν ξ := hh₁_fix (C.ν ξ) (Or.inr hν_in_Y₁)
        have hh₁_ν1_lt : h₁ (C.ν (ξ + 1)) < C.ν (ξ + 1) :=
          (hh₁_lt (C.ν (ξ + 1)) (Or.inr rfl)).trans_le hlam'_le_ν1
        have hh₁_ν1_gt : C.ν ξ < h₁ (C.ν (ξ + 1)) := by
          rw [← hh₁_ν]
          exact hh₁_cov.1.1 (Or.inl (Or.inr hν_in_Y₁)) (Or.inr (Or.inr rfl)) hν_lt_succ
        have hh₁_ν1_dvd : C.κ C.α ∣ h₁ (C.ν (ξ + 1)) :=
          hh₁_embed.2.1 (C.ν (ξ + 1)) (Or.inr (Or.inr rfl)) hν1_dvd
        have hν_le2_hν1 : C.leR 2 (C.ν ξ) (h₁ (C.ν (ξ + 1))) :=
          (C.ν_leR2_iff_dvd hξ ((C.inJ_of_succ_lt hltθ).2 ⟨hh₁_ν1_gt.le, hh₁_ν1_lt⟩)).2 hh₁_ν1_dvd
        have hdown1 : C.leR2_down (C.ν ξ) (h₁ (C.ν (ξ + 1))) :=
          ((C.leR2_iff_down_up hh₁_ν1_gt).1 hν_le2_hν1).1
        -- `Y₁ ∪ h₁ '' Y₂` is finite, `ρ`-closed, and in `[ν_ξ, h₁(ν_{ξ+1}))`
        let Z₂ : Set O := Y₁ ∪ h₁ '' Y₂
        have hZ₂_fin : Z₂.Finite :=
          (hY'fin.subset hY₁_sub).union ((hY'fin.subset hY₂_sub).image _)
        have hZ₂_ρ : IsClosed C.ρ Z₂ := by
          refine hY₁_ρ.union ?_
          intro z hz
          rcases hz with ⟨y, hy, rfl⟩
          set q := y / C.ρ
          set r := y % C.ρ
          have hr : r < C.ρ := Ordinal.mod_lt y C.ρ_pos.ne'
          have hy_eq : y = C.ρ * q + r := (Ordinal.div_add_mod y C.ρ).symm
          have hqY₂ : C.ρ * q ∈ Y₂ := hY₂_ρ y hy
          have hh₁_eq : h₁ y = h₁ (C.ρ * q) + r := by
            rw [hy_eq]; exact hh₁_cov.1.2.2 q r hr (Or.inr (Or.inl (hy_eq ▸ hy))) (Or.inr (Or.inl hqY₂))
          rcases hh₁_cov.1.2.1 (C.ρ * q) (Or.inr (Or.inl hqY₂)) (dvd_mul_right _ _) with ⟨q', hq'⟩
          rw [hh₁_eq, hq', mul_add_div_eq C.ρ_pos hr, ← hq']
          exact ⟨C.ρ * q, hqY₂, rfl⟩
        have hZ₂_int : ∀ z ∈ Z₂, C.ν ξ ≤ z ∧ z < h₁ (C.ν (ξ + 1)) := by
          intro z hz
          rcases hz with hz | ⟨y, hy, rfl⟩
          · refine ⟨(hY'int z hz.1).1, ?_⟩
            rw [← hh₁_fix z (Or.inr hz)]
            exact hh₁_cov.1.1 (Or.inl (Or.inr hz)) (Or.inr (Or.inr rfl)) (hY'int z hz.1).2
          · refine ⟨?_, hh₁_cov.1.1 (Or.inr (Or.inl hy)) (Or.inr (Or.inr rfl)) (hY'int y hy.1).2⟩
            rw [← hh₁_ν]
            exact hh₁_cov.1.1.monotoneOn (Or.inl (Or.inr hν_in_Y₁)) (Or.inr (Or.inl hy))
              (hY'int y hy.1).1
        rcases (C.leR2_down_iff hh₁_ν1_gt).1 hdown1 X' Z₂
            (C.kaClosure_finite hXfin) hZ₂_fin
            (C.kaClosure_closed_ρ hXρ) hZ₂_ρ
            (C.kaClosure_lt hXlt) hZ₂_int with
          ⟨h₂, hh₂_cov, hh₂_fix, hh₂_lt, hh₂_le1⟩
        have hmaps : Set.MapsTo h₁ (X ∪ Y) (X' ∪ Z₂) := by
          intro u hu
          rcases hu with hu | hu
          · left
            have hu' : u ∈ X' := C.subset_kaClosure X hu
            rw [hh₁_fix u (Or.inl hu')]
            exact hu'
          · right
            have hu' : u ∈ Y' := Or.inr (C.subset_kaClosure Y hu)
            by_cases hlt' : u < C.iota ξ lam'
            · left; rw [hh₁_fix u (Or.inr ⟨hu', hlt'⟩)]; exact ⟨hu', hlt'⟩
            · right; exact ⟨u, ⟨hu', not_lt.1 hlt'⟩, rfl⟩
        have hXY_sub : X ∪ Y ⊆ (X' ∪ Y₁) ∪ (Y₂ ∪ {C.ν (ξ + 1)}) := by
          intro u hu
          rcases hu with hu | hu
          · exact Or.inl (Or.inl (C.subset_kaClosure X hu))
          · have hu' : u ∈ Y' := Or.inr (C.subset_kaClosure Y hu)
            by_cases hlt' : u < C.iota ξ lam'
            · exact Or.inl (Or.inr ⟨hu', hlt'⟩)
            · exact Or.inr (Or.inl ⟨hu', not_lt.1 hlt'⟩)
        refine ⟨h₂ ∘ h₁, (hh₁_cov.mono hXY_sub).comp hmaps hh₂_cov, ?_, ?_, ?_⟩
        · intro x hx
          have hx' : x ∈ X' := C.subset_kaClosure X hx
          simp only [Function.comp_apply, hh₁_fix x (Or.inl hx'), hh₂_fix x hx']
        · intro y hy
          have hy' : y ∈ Y' := Or.inr (C.subset_kaClosure Y hy)
          by_cases hlt' : y < C.iota ξ lam'
          · simp only [Function.comp_apply, hh₁_fix y (Or.inr ⟨hy', hlt'⟩)]
            exact hh₂_lt y (Or.inl ⟨hy', hlt'⟩)
          · exact hh₂_lt (h₁ y) (Or.inr ⟨y, ⟨hy', not_lt.1 hlt'⟩, rfl⟩)
        · intro y hy hy1
          have hy' : y ∈ Y' := Or.inr (C.subset_kaClosure Y hy)
          have h1_img : C.leR 1 (h₁ y) (h₁ (C.ν (ξ + 1))) :=
            hh₁_cov.2 1 (Or.inl rfl) y (hXY_sub (Or.inr hy)) (C.ν (ξ + 1)) (Or.inr (Or.inr rfl)) hy1
          have hz_mem : h₁ y ∈ Z₂ := by
            by_cases hlt' : y < C.iota ξ lam'
            · rw [hh₁_fix y (Or.inr ⟨hy', hlt'⟩)]; exact Or.inl ⟨hy', hlt'⟩
            · exact Or.inr ⟨y, ⟨hy', not_lt.1 hlt'⟩, rfl⟩
          exact hh₂_le1 (h₁ y) hz_mem h1_img
      exact C.ν_not_leR2_succ hltθ
        ((C.leR2_iff_down_up hν_lt_succ).2 ⟨hdown, C.ν_leR2_up_succ hltθ⟩)
  · -- `(⇐)` Assume `lam + 1 ∈ dom(ι_ξ)` and `ι_ξ(lam') ≤^ρ_1 ι_ξ(lam + 1)`
    rintro ⟨hlam1, hR1⟩
    -- First show `α ∣ lam'` (hence `κ α ∣ ι_ξ(lam')`)
    have hlam'_dvd : C.α ∣ lam' := by
      by_contra hndvd
      have hr_pos : 0 < lam' % C.α := pos_iff_ne_zero.2 fun h0 => hndvd (dvd_iff_mod_eq_zero.2 h0)
      have hr_lt : lam' % C.α < C.α := Ordinal.mod_lt lam' C.α_pos.ne'
      have hκr_pos : 0 < C.κ (lam' % C.α) := by
        rw [← C.κ_zero]; exact C.κ_strictMono hr_pos
      have hκr_lt : C.κ (lam' % C.α) < C.κ C.α := C.κ_strictMono hr_lt
      have hq_le : lam' / C.α ≤ lam / C.α :=
        (Ordinal.mul_le_iff_le_div C.α_pos.ne').1 ((Ordinal.mul_div_le lam' C.α).trans hle)
      rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
      have hi_lam' : C.iota ξ lam' = C.κ C.α * (qν + lam' / C.α) + C.κ (lam' % C.α) := by
        unfold iota; rw [hqν, ← mul_add]
      rcases hq_le.eq_or_lt with hqeq | hqlt
      · -- Same `α`-block: `lam' % α < lam % α + 1 < α`, contradicts `κ_not_leR1` via `rtsi_shift`
        have hmod_le : lam' % C.α ≤ lam % C.α := by
          have := hle
          rw [← Ordinal.div_add_mod lam' C.α, ← Ordinal.div_add_mod lam C.α, hqeq] at this
          exact (Ordinal.isNormal_add_right _).strictMono.le_iff_le.1 this
        have hmod1_lt : lam % C.α + 1 < C.α := C.α_indecomp.add_lt (Ordinal.mod_lt lam C.α_pos.ne')
          (by have : (1 : O) ≤ C.ρ := Order.one_le_iff_pos.2 C.ρ_pos; exact this.trans_lt C.ρ_lt_α)
        have hi_lam1 : C.iota ξ (lam + 1) = C.κ C.α * (qν + lam' / C.α) + C.κ (lam % C.α + 1) := by
          rw [C.iota_succ, hqν, ← hqeq, ← mul_add]
        have hsmall := (C.rtsi_shift (qν + lam' / C.α) (C.κ (lam' % C.α)) (C.κ (lam % C.α + 1))
          1 (Or.inl rfl) hκr_pos (C.κ_strictMono.monotone (Order.lt_add_one_iff.2 hmod_le).le)
          (C.κ_strictMono hmod1_lt)).1 (hi_lam' ▸ hi_lam1 ▸ hR1)
        exact C.κ_not_leR1 (Order.lt_add_one_iff.2 hmod_le) hmod1_lt hsmall
      · -- Strictly earlier `α`-block: `ι_ξ(lam') < κ_α * (qν + lam'/α + 1) ≤ ι_ξ(lam + 1)`
        have hmid_le : C.κ C.α * (qν + lam' / C.α + 1) ≤ C.iota ξ (lam + 1) := by
          rw [C.iota_succ, hqν, ← mul_add]
          have h1' : qν + lam' / C.α + 1 ≤ qν + lam / C.α := by
            rw [add_assoc]; exact add_le_add_right (Order.add_one_le_of_lt hqlt) _
          exact (mul_le_mul_right h1' _).trans le_self_add
        have hlt_mid : C.iota ξ lam' ≤ C.κ C.α * (qν + lam' / C.α + 1) := by
          rw [hi_lam', mul_add (C.κ C.α) (qν + lam' / C.α) 1, mul_one]
          exact add_le_add_right hκr_lt.le _
        have hcross := C.leR_between_one hlt_mid hmid_le hR1
        exact C.rtsi_no_leR1_across_block (qν + lam' / C.α) (C.κ (lam' % C.α))
          hκr_pos hκr_lt (hi_lam' ▸ hcross)
    have hi_lam'_dvd : C.κ C.α ∣ C.iota ξ lam' := C.iota_dvd_of_dvd hξ hlam'_dvd
    -- Use `leA1_iff_cover` to show `lam' ≤^α_1 lam + 1`
    rw [C.leA1_iff_cover hlam'_lt]
    intro X Y hXfin hYfin hXα hYα hXlt hYint
    let X₀ : Set O := {0} ∪ {σ ∈ X | ∃ σ' ∈ Y, C.leA 2 σ σ'}
    have hX₀_dvd : ∀ σ ∈ X₀, C.α ∣ σ := by
      intro σ hσ
      rcases hσ with rfl | ⟨hσX, σ', hσ'Y, h2⟩
      · exact dvd_zero C.α
      · exact C.leA_div_left ((hXlt σ hσX).trans_le (hYint σ' hσ'Y).1) (C.leA_two_to_one h2)
    have hX₀_α : IsClosed C.α X₀ := IsClosed.of_dvd C.α_pos hX₀_dvd
    have hX₀_fin : X₀.Finite :=
      (Set.finite_singleton 0).union (hXfin.subset fun _ h => h.1)
    have hX₀_lt : ∀ σ ∈ X₀, σ < lam' := by
      intro σ hσ
      rcases hσ with rfl | ⟨hσX, _⟩
      · exact Order.one_le_iff_pos.1 h1
      · exact hXlt σ hσX
    -- `ι_ξ '' X₀` consists of multiples of `κ α`, hence `LocIncomp`
    have hiX₀_loc : C.LocIncomp (C.iota ξ '' X₀) :=
      C.LocIncomp_of_dvd fun _ ⟨σ, hσ, h⟩ => h ▸ C.iota_dvd_of_dvd hξ (hX₀_dvd σ hσ)
    -- `Y*` locally incompressible in `[ι_ξ(lam'), ι_ξ(lam + 1))` containing `ι_ξ '' Y`
    have hμ₂_dvd : C.κ C.α ∣ C.ν ξ + C.κ C.α * (lam / C.α) :=
      add_dvd_of_dvd (C.ν_dvd ξ hξ) (dvd_mul_right _ _)
    have hμ₁_le_μ₂ : C.iota ξ lam' ≤ C.ν ξ + C.κ C.α * (lam / C.α) := by
      rcases hlam'_dvd with ⟨q', rfl⟩
      rw [C.iota_mul ξ q']
      have hq'le : q' ≤ lam / C.α := (Ordinal.mul_le_iff_le_div C.α_pos.ne').1 hle
      exact add_le_add_right (mul_le_mul_right hq'le _) _
    have hmod1_lt : lam % C.α + 1 < C.α := C.α_indecomp.add_lt (Ordinal.mod_lt lam C.α_pos.ne')
      (by have : (1 : O) ≤ C.ρ := Order.one_le_iff_pos.2 C.ρ_pos; exact this.trans_lt C.ρ_lt_α)
    rcases C.LocIncomp_exists_in_interval (hYfin.image (C.iota ξ))
        hi_lam'_dvd hμ₂_dvd hμ₁_le_μ₂ hmod1_lt
        (fun z ⟨y, hy, hz⟩ => hz ▸ ⟨(C.iota_strictMono ξ).monotone (hYint y hy).1,
          by rw [← C.iota_succ]; exact C.iota_strictMono ξ (hYint y hy).2⟩) with
      ⟨Ystar, hYstar_fin, hYstar_loc, hYstar_sub, hYstar_int⟩
    -- Build finite `ρ`-closed `RX ⊆ ι_ξ(lam')` (containing `ι_ξ '' X₀` and `ι_ξ '' X`)
    -- and `RY ⊆ [ι_ξ(lam'), ι_ξ(lam + 1))` (containing `Ystar`)
    -- Wait: to make `RX` and `RY` `ρ`-closed, close under `fun z => C.ρ * (z / C.ρ)`!
    let rClose : Set O → Set O := fun S => S ∪ (fun z => C.ρ * (z / C.ρ)) '' S
    have hrClose_fin : ∀ {S : Set O}, S.Finite → (rClose S).Finite := fun hS =>
      hS.union (hS.image _)
    have hrClose_ρ : ∀ (S : Set O), IsClosed C.ρ (rClose S) := by
      intro S z hz
      rcases hz with hz | ⟨w, hw, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
      · have hdiv : C.ρ * (w / C.ρ) / C.ρ = w / C.ρ := by
          simpa using mul_add_div_eq C.ρ_pos C.ρ_pos (δ := w / C.ρ)
        rw [hdiv]; exact Or.inr ⟨w, hw, rfl⟩
    let RX : Set O := rClose (C.iota ξ '' (X₀ ∪ X))
    let RY : Set O := rClose Ystar
    have hRX_lt : ∀ z ∈ RX, z < C.iota ξ lam' := by
      intro z hz
      have h0 : ∀ w ∈ C.iota ξ '' (X₀ ∪ X), w < C.iota ξ lam' := by
        rintro w ⟨u, hu | hu, rfl⟩
        · exact C.iota_strictMono ξ (hX₀_lt u hu)
        · exact C.iota_strictMono ξ (hXlt u hu)
      rcases hz with hz | ⟨w, hw, rfl⟩
      · exact h0 z hz
      · exact (Ordinal.mul_div_le w C.ρ).trans_lt (h0 w hw)
    have hRY_int : ∀ z ∈ RY, C.iota ξ lam' ≤ z ∧ z < C.iota ξ (lam + 1) := by
      intro z hz
      have h0 : ∀ w ∈ Ystar, C.iota ξ lam' ≤ w ∧ w < C.iota ξ (lam + 1) := fun w hw => by
        have := hYstar_int w hw; rwa [← C.iota_succ] at this
      rcases hz with hz | ⟨w, hw, rfl⟩
      · exact h0 z hz
      · refine ⟨?_, (Ordinal.mul_div_le w C.ρ).trans_lt (h0 w hw).2⟩
        rcases dvd_trans C.ρ_dvd_κα hi_lam'_dvd with ⟨q, hq⟩
        rw [hq]
        exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq ▸ (h0 w hw).1)) _
    rcases (C.leR1_iff_cover hi_lt).1 hR1 RX RY
        (hrClose_fin ((hX₀_fin.union hXfin).image _)) (hrClose_fin hYstar_fin)
        (hrClose_ρ _) (hrClose_ρ _) hRX_lt hRY_int with
      ⟨h, hh_cov, hh_fix, hh_lt⟩
    -- Apply `lemma_3_2_part2` to `Z := X₀ ∪ Y` and `Zstar := C.iota ξ '' X₀ ∪ Ystar`
    let Zstar : Set O := C.iota ξ '' X₀ ∪ Ystar
    have hZstar_sub_dom : Zstar ⊆ RX ∪ RY := by
      intro z hz
      rcases hz with ⟨u, hu, rfl⟩ | hz
      · exact Or.inl (Or.inl ⟨u, Or.inl hu, rfl⟩)
      · exact Or.inr (Or.inl hz)
    have hZstar_J : ∀ y ∈ Zstar, C.inJ ξ y := by
      intro y hy
      have hy_ge : C.ν ξ ≤ y := by
        rcases hy with ⟨u, _, rfl⟩ | hy
        · exact C.ν_le_iota ξ u
        · exact (C.ν_le_iota ξ lam').trans (hYstar_int y hy).1
      have hy_lt : y < C.iota ξ (lam + 1) := by
        rcases hy with ⟨u, hu, rfl⟩ | hy
        · exact (C.iota_strictMono ξ (hX₀_lt u hu)).trans hi_lt
        · have := (hYstar_int y hy).2; rwa [← C.iota_succ] at this
      exact C.inJ_of_lt_inJbar hξ hlam1 hy_ge hy_lt
    have hh_J : ∀ y ∈ Zstar, C.inJ ξ (h y) := by
      intro y hy
      have hhy_ge : C.ν ξ ≤ h y := by
        have hν_mem : C.ν ξ ∈ Zstar := Or.inl ⟨0, Or.inl rfl, C.iota_zero ξ⟩
        have hν_fix : h (C.ν ξ) = C.ν ξ := hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩)
        rw [← hν_fix]
        exact hh_cov.1.1.monotoneOn (hZstar_sub_dom hν_mem) (hZstar_sub_dom hy)
          (C.inJbar_ge (C.inJ_to_bar (hZstar_J y hy)))
      have hhy_lt : h y < C.iota ξ (lam + 1) := by
        rcases hy with ⟨u, hu, rfl⟩ | hy
        · rw [hh_fix (C.iota ξ u) (Or.inl ⟨u, Or.inl hu, rfl⟩)]
          exact (C.iota_strictMono ξ (hX₀_lt u hu)).trans hi_lt
        · exact (hh_lt y (Or.inl hy)).trans hi_lt
      exact C.inJ_of_lt_inJbar hξ hlam1 hhy_ge hhy_lt
    have hh_phi : ∀ y ∈ Zstar, C.phi ξ (h y) ≤ lam := by
      intro y hy
      have hhy_lt : h y < C.iota ξ (lam + 1) := by
        rcases hy with ⟨u, hu, rfl⟩ | hy
        · rw [hh_fix (C.iota ξ u) (Or.inl ⟨u, Or.inl hu, rfl⟩)]
          exact (C.iota_strictMono ξ (hX₀_lt u hu)).trans hi_lt
        · exact (hh_lt y (Or.inl hy)).trans hi_lt
      exact C.phi_le_of_lt_iota_succ (C.inJbar_ge (C.inJ_to_bar (hh_J y hy))) hhy_lt
    have hZ_le : ∀ x ∈ X₀ ∪ Y, x ≤ lam := by
      intro x hx
      rcases hx with hx | hx
      · exact (hX₀_lt x hx).le.trans hle
      · exact Order.lt_add_one_iff.1 (hYint x hx).2
    have hZ_sub_Zstar : C.iota ξ '' (X₀ ∪ Y) ⊆ Zstar := by
      rintro _ ⟨u, hu | hu, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr (hYstar_sub ⟨u, hu, rfl⟩)
    rcases C.lemma_3_2_part2 hξ hHyp hZ_le (hX₀_α.union hYα) (Or.inl (Or.inl rfl))
        (C.LocIncomp_union hiX₀_loc hYstar_loc) hZ_sub_Zstar hZstar_J
        (hh_cov.mono hZstar_sub_dom)
        (hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩))
        hh_J hh_phi with
      ⟨h', hh'_cov, _, hh'_claim, hh'_eq⟩
    -- Check `h'` fixes `X₀`, maps `Y` into `< lam'`, and maps `Y` above `X`
    have hh'_fix_X₀ : ∀ σ ∈ X₀, h' σ = σ := by
      intro σ hσ
      have heq := hh'_eq σ 0 (hX₀_dvd σ hσ) C.α_pos (by simpa using (Or.inl hσ : σ ∈ X₀ ∪ Y))
      simp only [add_zero] at heq
      rw [heq, hh_fix (C.iota ξ σ) (Or.inl ⟨σ, Or.inl hσ, rfl⟩), C.phi_iota]
    have hh'_Y_lt : ∀ y ∈ Y, h' y < lam' := by
      intro y hy
      have h1' : h' y ≤ C.phi ξ (h (C.iota ξ y)) := hh'_claim y (Or.inr hy)
      have hhy_lt : h (C.iota ξ y) < C.iota ξ lam' :=
        hh_lt (C.iota ξ y) (Or.inl (hYstar_sub ⟨y, hy, rfl⟩))
      have hhy_ge : C.ν ξ ≤ h (C.iota ξ y) :=
        C.inJbar_ge (C.inJ_to_bar (hh_J (C.iota ξ y) (Or.inr (hYstar_sub ⟨y, hy, rfl⟩))))
      have hphi_lt : C.phi ξ (h (C.iota ξ y)) < lam' := by
        by_contra! hge
        have hle_i := (C.iota_strictMono ξ).monotone hge
        set z := h (C.iota ξ y)
        set μ := C.κ C.α * (z / C.κ C.α)
        set χ := z % C.κ C.α
        have hχ : χ < C.κ C.α := Ordinal.mod_lt z C.κα_pos.ne'
        have hμ_ge : C.ν ξ ≤ μ := by
          rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
          rw [hqν] at hhy_ge ⊢
          exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hhy_ge) _
        have hphi_z : C.phi ξ z = C.phi ξ μ + C.index χ := by
          have hz_eq : z = μ + χ := (Ordinal.div_add_mod z (C.κ C.α)).symm
          rw [hz_eq, C.phi_add_small hξ hμ_ge (dvd_mul_right _ _) hχ]
        rcases (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).2 with ⟨d, hd⟩
        have hle_z : C.iota ξ (C.phi ξ z) ≤ z := by
          rw [hphi_z, hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ) (C.index_lt χ hχ),
            ← hd, (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).1]
          calc μ + C.κ (C.index χ) ≤ μ + χ := add_le_add_right (C.κ_index_le χ hχ) _
            _ = z := Ordinal.div_add_mod z (C.κ C.α)
        exact hhy_lt.not_ge (hle_i.trans hle_z)
      exact h1'.trans_lt hphi_lt
    have hh'_Y_gt_X : ∀ x ∈ X, ∀ y ∈ Y, x < h' y := by
      intro x hx y hy
      set σ := C.α * (y / C.α)
      set γ := y % C.α
      have hγ : γ < C.α := Ordinal.mod_lt y C.α_pos.ne'
      have hy_eq : y = σ + γ := (Ordinal.div_add_mod y C.α).symm
      have hσY : σ ∈ Y := hYα y hy
      have heq : h' y = C.phi ξ (h (C.iota ξ σ)) + γ := by
        rw [hy_eq]; exact hh'_eq σ γ (dvd_mul_right _ _) hγ (Or.inr (hy_eq ▸ hy))
      have hix_lt_hσ : C.iota ξ x < h (C.iota ξ σ) := by
        have hx_mem : C.iota ξ x ∈ RX := Or.inl ⟨x, Or.inr hx, rfl⟩
        have hσ_mem : C.iota ξ σ ∈ RY := Or.inl (hYstar_sub ⟨σ, hσY, rfl⟩)
        have hlt_i : C.iota ξ x < C.iota ξ σ :=
          C.iota_strictMono ξ ((hXlt x hx).trans_le (hYint σ hσY).1)
        rw [← hh_fix (C.iota ξ x) hx_mem]
        exact hh_cov.1.1 (Or.inl hx_mem) (Or.inr hσ_mem) hlt_i
      have hx_lt_phi : x < C.phi ξ (h (C.iota ξ σ)) := by
        have hσ_mem := hYstar_sub ⟨σ, hσY, rfl⟩
        have hhh_ge : C.ν ξ ≤ h (C.iota ξ σ) :=
          C.inJbar_ge (C.inJ_to_bar (hh_J _ (Or.inr hσ_mem)))
        have hhh_dvd : C.κ C.α ∣ h (C.iota ξ σ) := by
          have hν_mem : C.ν ξ ∈ Zstar := Or.inl ⟨0, Or.inl rfl, C.iota_zero ξ⟩
          have h2 : C.leR 2 (C.ν ξ) (C.iota ξ σ) :=
            (C.ν_leR2_iff_dvd hξ (hZstar_J _ (Or.inr hσ_mem))).2
              (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _))
          have h2' : C.leR 2 (C.ν ξ) (h (C.iota ξ σ)) := by
            rw [← hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩)]
            exact hh_cov.2 2 (Or.inr rfl) (C.ν ξ) (hZstar_sub_dom hν_mem)
              (C.iota ξ σ) (hZstar_sub_dom (Or.inr hσ_mem)) h2
          exact (C.ν_leR2_iff_dvd hξ (hh_J _ (Or.inr hσ_mem))).1 h2'
        by_contra! hge
        have hi_le := (C.iota_strictMono ξ).monotone hge
        rw [(C.iota_phi_of_dvd hξ hhh_ge hhh_dvd).1] at hi_le
        exact hix_lt_hσ.not_ge hi_le
      exact hx_lt_phi.trans_le (heq ▸ le_self_add)
    -- Extend `h'` from `X₀ ∪ Y` to `X ∪ Y` via `cover_extend_A`
    have hX₀_sub : X₀ ⊆ X ∪ {0} := by
      intro σ hσ; rcases hσ with rfl | ⟨hσX, _⟩; exacts [Or.inr rfl, Or.inl hσX]
    rcases C.cover_extend_A hX₀_sub (fun x hx h2 => Or.inr ⟨hx, h2⟩) hXlt
        hh'_cov hh'_fix_X₀ hh'_Y_gt_X hh'_Y_lt with
      ⟨f, hf_cov, hf_fix, hf_Y⟩
    exact ⟨f, hf_cov, hf_fix, fun y hy => hf_Y y hy ▸ hh'_Y_lt y hy⟩

/-- Every nonzero multiple of `α` is a limit ordinal (since `α` is an epsilon number). -/
theorem isSuccLimit_of_dvd_α {x : O} (hpos : 0 < x) (hdvd : C.α ∣ x) : IsSuccLimit x := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff_ne_bot.2 hpos.ne', fun b hb => ?_⟩
  have hlt : b < C.α * q := hb.lt
  have hq_lt : b / C.α < q := (Ordinal.lt_mul_iff_div_lt C.α_pos.ne').1 hlt
  have hrem_lt : b % C.α < C.α := Ordinal.mod_lt b C.α_pos.ne'
  have h1α : (1 : O) < C.α := (Order.one_le_iff_pos.2 C.ρ_pos).trans_lt C.ρ_lt_α
  have hrem1_lt : b % C.α + 1 < C.α := C.α_indecomp.add_lt hrem_lt h1α
  have hb1_lt : b + 1 < C.α * q := by
    have hbeq : b + 1 = C.α * (b / C.α) + (b % C.α + 1) := by
      rw [← add_assoc, Ordinal.div_add_mod]
    rw [hbeq]
    exact C.α_indecomp.add_lt_mul_of_lt hq_lt hrem1_lt
  exact hb.2 (Order.lt_succ b) (Order.succ_eq_add_one b ▸ hb1_lt)

/-- **Carlson (2016) Part II, Theorem 3.3 (Order Reduction Theorem)**:
For every `ξ < θ₂`, every `lam ∈ dom(ι_ξ)`, every `1 ≤ lam' ≤ lam`, and `k ∈ {1, 2}`:
`lam' ≤^α_k lam ↔ ι_ξ(lam') ≤^ρ_k ι_ξ(lam)`. -/
theorem order_reduction_theorem {ξ : O} (hξ : (ξ : WithTop O) < C.θ₂) :
    ∀ {lam : O}, C.domIota ξ lam → C.OrderRedHyp ξ lam := by
  intro lam
  refine wellFounded_lt.induction (C := fun l => C.domIota ξ l → C.OrderRedHyp ξ l) lam ?_
  intro lam IH hlam
  -- First establish `k = 1` for all `1 ≤ σ ≤ τ ≤ lam`
  have h1_all : ∀ σ τ, 1 ≤ σ → σ ≤ τ → τ ≤ lam →
      (C.leA 1 σ τ ↔ C.leR 1 (C.iota ξ σ) (C.iota ξ τ)) := by
    intro σ τ h1 hle hτlam
    rcases hτlam.eq_or_lt with hτeq | hτlt
    · subst τ
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨fun _ => C.leR_refl 1 (Or.inl rfl) _, fun _ => C.leA_refl 1 (Or.inl rfl) _⟩
      · -- `1 ≤ σ < lam`
        by_cases hsucc : ∃ μ, lam = μ + 1
        · -- Successor case `lam = μ + 1` for `k = 1`
          rcases hsucc with ⟨μ, rfl⟩
          have hμ_lt : μ < μ + 1 := Order.lt_succ μ
          have hσ_le_μ : σ ≤ μ := Order.lt_add_one_iff.1 hlt
          have hμ_dom : C.domIota ξ μ := C.domIota_down hlam hμ_lt.le
          have h3 := C.lemma_3_2_part3 hξ hμ_dom (IH μ hμ_lt hμ_dom) h1 hσ_le_μ
          simpa [hlam] using h3
        · -- Limit case for `k = 1`
          have hlim : IsSuccLimit lam := by
            rw [Order.isSuccLimit_iff]
            have hpos : 0 < lam := (Order.one_le_iff_pos.1 h1).trans hlt
            refine ⟨not_isMin_iff_ne_bot.2 hpos.ne', fun b hb => ?_⟩
            have hlt_b : b < lam := hb.lt
            have hsucc_lt : Order.succ b < lam := by
              by_contra hge
              have heq : lam = Order.succ b := le_antisymm (not_lt.1 hge) (Order.succ_le_of_lt hlt_b)
              exact hsucc ⟨b, by rwa [Order.succ_eq_add_one] at heq⟩
            exact hb.2 (Order.lt_succ b) hsucc_lt
          constructor
          · intro hA1
            have hi_lim : IsSuccLimit (C.iota ξ lam) := by
              rw [Order.isSuccLimit_iff]
              have hpos_i : 0 < C.iota ξ lam :=
                (zero_le.trans_lt (C.iota_strictMono ξ ((Order.one_le_iff_pos.1 h1).trans hlt)))
              refine ⟨not_isMin_iff_ne_bot.2 hpos_i.ne', fun b hb => ?_⟩
              have hex : ∃ μ < lam, b < C.iota ξ μ := by
                by_contra! hall
                exact hb.lt.not_ge ((Order.isNormal_iff.1 (C.iota_isNormal ξ)).2 lam hlim b hall)
              rcases hex with ⟨μ, hμlt, hbμ⟩
              exact hb.2 hbμ (C.iota_strictMono ξ hμlt)
            apply C.leR_one_limit hi_lim (C.iota_strictMono ξ hlt)
            intro z hz1 hz2
            -- Find `μ < lam` with `z < ι_ξ(μ)` via normality of `ι_ξ`
            have hex : ∃ μ < lam, z < C.iota ξ μ := by
              by_contra! hall
              have hge := (Order.isNormal_iff.1 (C.iota_isNormal ξ)).2 lam hlim z hall
              exact hz2.not_ge hge
            rcases hex with ⟨μ, hμlt, hzμ⟩
            set μ' := max σ μ
            have hμ'lt : μ' < lam := max_lt hlt hμlt
            have hA1' : C.leA 1 σ μ' := C.leA_between_one (le_max_left σ μ) hμ'lt.le hA1
            have hR1' : C.leR 1 (C.iota ξ σ) (C.iota ξ μ') :=
              (IH μ' hμ'lt (C.domIota_down hlam hμ'lt.le) σ μ' h1 (le_max_left σ μ) le_rfl 1 (Or.inl rfl)).1 hA1'
            exact C.leR_between_one hz1 (hzμ.le.trans ((C.iota_strictMono ξ).monotone (le_max_right σ μ))) hR1'
          · intro hR1
            apply C.leA_one_limit hlim hlt
            intro z hz1 hz2
            have hR1' : C.leR 1 (C.iota ξ σ) (C.iota ξ z) :=
              C.leR_between_one ((C.iota_strictMono ξ).monotone hz1)
                ((C.iota_strictMono ξ).monotone hz2.le) hR1
            exact (IH z hz2 (C.domIota_down hlam hz2.le) σ z h1 hz1 le_rfl 1 (Or.inl rfl)).2 hR1'
    · exact IH τ hτlt (C.domIota_down hlam hτlt.le) σ τ h1 hle le_rfl 1 (Or.inl rfl)
  -- Now prove `OrderRedHyp ξ lam` for both `k = 1` and `k = 2`
  intro σ τ h1 hle hτlam k hk
  rcases hk with rfl | rfl
  · exact h1_all σ τ h1 hle hτlam
  · rcases hτlam.eq_or_lt with hτeq | hτlt
    · subst τ
      rcases hle.eq_or_lt with rfl | hlt
      · exact ⟨fun _ => C.leR_refl 2 (Or.inr rfl) _, fun _ => C.leA_refl 2 (Or.inr rfl) _⟩
      · -- `1 ≤ σ < lam`, `k = 2`
        have hi_lt : C.iota ξ σ < C.iota ξ lam := C.iota_strictMono ξ hlt
        have hIH_strict : ∀ σ' τ', 1 ≤ σ' → σ' ≤ τ' → τ' < lam → ∀ k', k' = 1 ∨ k' = 2 →
            (C.leA k' σ' τ' ↔
              C.leR k' (C.ν ξ + C.κ C.α * (σ' / C.α) + C.κ (σ' % C.α))
                (C.ν ξ + C.κ C.α * (τ' / C.α) + C.κ (τ' % C.α))) :=
          fun σ' τ' h1' hle' hlt' k' hk' =>
            IH τ' hlt' (C.domIota_down hlam hlt'.le) σ' τ' h1' hle' le_rfl k' hk'
        constructor
        · -- `(⇒)` Assume `σ ≤^α_2 lam`
          intro hA2
          rw [C.leR2_iff_down_up hi_lt]
          refine ⟨?_, C.leR2_up_of_leA2 hξ h1 hlt hlam hIH_strict hA2⟩
          -- Prove `leR2_down (ι_ξ σ) (ι_ξ lam)`
          have hσ_dvd : C.α ∣ σ := C.leA_div_left hlt (C.leA_two_to_one hA2)
          have hlam_dvd : C.α ∣ lam := by
            rcases (C.leA_two_limit_mul hlt hA2).2 with ⟨q, _, hq⟩; exact ⟨q, hq⟩
          have hi_σ_dvd : C.κ C.α ∣ C.iota ξ σ := C.iota_dvd_of_dvd hξ hσ_dvd
          have hi_lam_dvd : C.κ C.α ∣ C.iota ξ lam := C.iota_dvd_of_dvd hξ hlam_dvd
          have hlam_lim : IsSuccLimit lam :=
            C.isSuccLimit_of_dvd_α ((Order.one_le_iff_pos.1 h1).trans hlt) hlam_dvd
          rw [C.leR2_down_iff hi_lt]
          intro X Y hXfin hYfin hXρ hYρ hXlt hYint
          let X' : Set O := C.kaClosure X
          let Y' : Set O := C.kaClosure Y
          have hX'fin : X'.Finite := C.kaClosure_finite hXfin
          have hY'fin : Y'.Finite := C.kaClosure_finite hYfin
          have hX'κα : IsClosed (C.κ C.α) X' := C.kaClosure_closed_κα X
          have hY'κα : IsClosed (C.κ C.α) Y' := C.kaClosure_closed_κα Y
          have hX'lt : ∀ x ∈ X', x < C.iota ξ σ := C.kaClosure_lt hXlt
          have hY'int : ∀ y ∈ Y', C.iota ξ σ ≤ y ∧ y < C.iota ξ lam := fun y hy =>
            ⟨C.kaClosure_ge hi_σ_dvd (fun u hu => (hYint u hu).1) y hy,
             C.kaClosure_lt (fun u hu => (hYint u hu).2) y hy⟩
          -- Every `y ∈ Y'` has `ϕ_ξ(y) < lam` (since `y < ι_ξ(lam)` and `κ α ∣ ι_ξ(lam)`)
          have hY'_phi_lt : ∀ y ∈ Y', C.phi ξ y < lam := by
            intro y hy
            have hy_ge : C.ν ξ ≤ y := (C.ν_le_iota ξ σ).trans (hY'int y hy).1
            by_contra! hge
            have hle_i := (C.iota_strictMono ξ).monotone hge
            set μ := C.κ C.α * (y / C.κ C.α)
            set χ := y % C.κ C.α
            have hχ : χ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
            have hμ_ge : C.ν ξ ≤ μ := by
              rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
              have hle2 : C.κ C.α * qν ≤ y := hqν ▸ hy_ge
              rw [hqν]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle2) _
            have hphi_y : C.phi ξ y = C.phi ξ μ + C.index χ := by
              have hy_eq : y = μ + χ := (Ordinal.div_add_mod y (C.κ C.α)).symm
              rw [hy_eq, C.phi_add_small hξ hμ_ge (dvd_mul_right _ _) hχ]
            rcases (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).2 with ⟨d, hd⟩
            have hle_y : C.iota ξ (C.phi ξ y) ≤ y := by
              rw [hphi_y, hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ) (C.index_lt χ hχ),
                ← hd, (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).1]
              calc μ + C.κ (C.index χ) ≤ μ + χ := add_le_add_right (C.κ_index_le χ hχ) _
                _ = y := Ordinal.div_add_mod y (C.κ C.α)
            exact (hY'int y hy).2.not_ge (hle_i.trans hle_y)
          -- Pick `lam₀ < lam` upper bounding `{σ} ∪ ϕ_ξ '' Y'`
          have hex_lam₀ : ∃ lam₀ < lam, σ ≤ lam₀ ∧ ∀ y ∈ Y', C.phi ξ y ≤ lam₀ := by
            rcases Y'.eq_empty_or_nonempty with hYempty | hYne
            · exact ⟨σ, hlt, le_rfl, fun y hy => by rw [hYempty] at hy; exact False.elim hy⟩
            · rcases hY'fin.toFinset.exists_max_image (C.phi ξ)
                  (by rcases hYne with ⟨y, hy⟩; exact ⟨y, hY'fin.mem_toFinset.2 hy⟩) with ⟨y₀, hy₀, hmax⟩
              have hy₀' : y₀ ∈ Y' := hY'fin.mem_toFinset.1 hy₀
              exact ⟨max σ (C.phi ξ y₀), max_lt hlt (hY'_phi_lt y₀ hy₀'), le_max_left _ _,
                fun y hy => (hmax y (hY'fin.mem_toFinset.2 hy)).trans (le_max_right _ _)⟩
          rcases hex_lam₀ with ⟨lam₀, hlam₀_lt, hσ_le_lam₀, hY'_phi_le⟩
          let X₀ : Set O := {C.ν ξ} ∪ {μ ∈ X' | ∃ μ' ∈ Y', C.leR 2 μ μ'}
          have hX₀_ge : ∀ μ ∈ X₀, C.ν ξ ≤ μ := by
            intro μ hμ
            rcases hμ with rfl | ⟨_, μ', hμ'Y, h2⟩
            · exact le_rfl
            · by_contra! hlt_ν
              have hμ'_inJ : C.inJbar ξ μ' :=
                C.inJbar_down hlam ((C.ν_le_iota ξ σ).trans (hY'int μ' hμ'Y).1) (hY'int μ' hμ'Y).2.le
              exact C.leR2_Jbar_lower_bound hξ hμ'_inJ h2 hlt_ν
          have hX₀_dvd : ∀ μ ∈ X₀, C.κ C.α ∣ μ := by
            intro μ hμ
            rcases hμ with rfl | ⟨hμX, μ', hμ'Y, h2⟩
            · exact C.ν_dvd ξ hξ
            · by_contra hndvd
              have hrem_pos : 0 < μ % C.κ C.α := pos_iff_ne_zero.2 fun h0 =>
                hndvd (dvd_iff_mod_eq_zero.2 h0)
              have hrem_lt : μ % C.κ C.α < C.κ C.α := Ordinal.mod_lt μ C.κα_pos.ne'
              have hq_lt : μ / C.κ C.α < C.iota ξ σ / C.κ C.α := by
                rcases hi_σ_dvd with ⟨d', hd'⟩
                have hdiv' : C.iota ξ σ / C.κ C.α = d' := by
                  rw [hd']; simpa using mul_add_div_eq C.κα_pos C.κα_pos (δ := d')
                rw [hdiv']; exact (Ordinal.lt_mul_iff_div_lt C.κα_pos.ne').1 (hd' ▸ hX'lt μ hμX)
              have hq_le' : C.iota ξ σ / C.κ C.α ≤ μ' / C.κ C.α :=
                (Ordinal.mul_le_iff_le_div C.κα_pos.ne').1
                  ((Ordinal.mul_div_le (C.iota ξ σ) (C.κ C.α)).trans (hY'int μ' hμ'Y).1)
              exact C.rtsi_no_cross_small (μ / C.κ C.α) (μ' / C.κ C.α)
                (μ % C.κ C.α) (μ' % C.κ C.α) 2 (Or.inr rfl)
                (hq_lt.trans_le hq_le') hrem_pos hrem_lt (Ordinal.mod_lt μ' C.κα_pos.ne')
                ((Ordinal.div_add_mod μ (C.κ C.α)).symm ▸ (Ordinal.div_add_mod μ' (C.κ C.α)).symm ▸ h2)
          have hX₀_closed_κα : IsClosed (C.κ C.α) X₀ := IsClosed.of_dvd C.κα_pos hX₀_dvd
          let X'_ge : Set O := {x ∈ X' | C.ν ξ ≤ x}
          have hX'_ge_κα : IsClosed (C.κ C.α) X'_ge := by
            intro x hx
            refine ⟨hX'κα x hx.1, ?_⟩
            rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
            have hle2 : C.κ C.α * qν ≤ x := hqν ▸ hx.2
            rw [hqν]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle2) _
          let A_X : Set O := {0} ∪ C.phi ξ '' X'_ge
          let A_Y : Set O := C.phi ξ '' Y'
          have hAX_fin : A_X.Finite :=
            (Set.finite_singleton 0).union ((hX'fin.subset fun _ h => h.1).image _)
          have hAY_fin : A_Y.Finite := hY'fin.image _
          have hAX_α : IsClosed C.α A_X := by
            intro z hz
            rcases hz with rfl | ⟨x, hx, rfl⟩
            · simp [Ordinal.zero_div]; exact Or.inl rfl
            · exact Or.inr (C.isClosed_image_phi hξ (fun u hu => hu.2) hX'_ge_κα _ ⟨x, hx, rfl⟩)
          have hAY_α : IsClosed C.α A_Y :=
            C.isClosed_image_phi hξ (fun y hy => (C.ν_le_iota ξ σ).trans (hY'int y hy).1) hY'κα
          have hAX_lt : ∀ z ∈ A_X, z < σ := by
            intro z hz
            rcases hz with rfl | ⟨x, hx, rfl⟩
            · exact Order.one_le_iff_pos.1 h1
            · by_contra! hge
              have hle_i := (C.iota_strictMono ξ).monotone hge
              set μ := C.κ C.α * (x / C.κ C.α)
              set χ := x % C.κ C.α
              have hχ : χ < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
              have hμ_ge : C.ν ξ ≤ μ := (hX'_ge_κα x hx).2
              have hphi_x : C.phi ξ x = C.phi ξ μ + C.index χ := by
                have hx_eq : x = μ + χ := (Ordinal.div_add_mod x (C.κ C.α)).symm
                rw [hx_eq, C.phi_add_small hξ hμ_ge (dvd_mul_right _ _) hχ]
              rcases (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).2 with ⟨d, hd⟩
              have hle_x : C.iota ξ (C.phi ξ x) ≤ x := by
                rw [hphi_x, hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ) (C.index_lt χ hχ),
                  ← hd, (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).1]
                calc μ + C.κ (C.index χ) ≤ μ + χ := add_le_add_right (C.κ_index_le χ hχ) _
                  _ = x := Ordinal.div_add_mod x (C.κ C.α)
              exact (hX'lt x hx.1).not_ge (hle_i.trans hle_x)
          have hAY_int : ∀ z ∈ A_Y, σ ≤ z ∧ z < lam := by
            intro z hz
            rcases hz with ⟨y, hy, rfl⟩
            refine ⟨?_, hY'_phi_lt y hy⟩
            have := C.phi_mono (C.ν_le_iota ξ σ) (hY'int y hy).1
            rwa [C.phi_iota] at this
          have hA2_down : C.leA2_down σ lam := ((C.leA2_iff_down_up hlt).1 hA2).1
          rcases (C.leA2_down_iff hlt).1 hA2_down A_X A_Y hAX_fin hAY_fin hAX_α hAY_α hAX_lt hAY_int with
            ⟨g, hg_cov, hg_fix, hg_lt, hg_le1⟩
          -- Apply `lemma_3_2_part1` at `lam₀ < lam`
          have hsub_AX : C.phi ξ '' (X₀ ∪ Y') ⊆ A_X ∪ A_Y := by
            intro z hz
            rcases hz with ⟨u, hu | hu, rfl⟩
            · left
              rcases hu with rfl | ⟨hX', hw⟩
              · rw [C.phi_ν]; exact Or.inl rfl
              · exact Or.inr ⟨u, ⟨hX', hX₀_ge u (Or.inr ⟨hX', hw⟩)⟩, rfl⟩
            · exact Or.inr ⟨u, hu, rfl⟩
          have hZ_ge : ∀ x ∈ X₀ ∪ Y', C.ν ξ ≤ x := by
            intro x hx
            rcases hx with hx | hx
            · exact hX₀_ge x hx
            · exact (C.ν_le_iota ξ σ).trans (hY'int x hx).1
          have hZ_phi : ∀ x ∈ X₀ ∪ Y', C.phi ξ x ≤ lam₀ := by
            intro x hx
            rcases hx with hx | hx
            · have hmem : C.phi ξ x ∈ A_X := by
                rcases hx with rfl | ⟨hX', hw⟩
                · rw [C.phi_ν]; exact Or.inl rfl
                · exact Or.inr ⟨x, ⟨hX', hX₀_ge x (Or.inr ⟨hX', hw⟩)⟩, rfl⟩
              exact (hAX_lt _ hmem).le.trans hσ_le_lam₀
            · exact hY'_phi_le x hx
          have hlam₀_dom : C.domIota ξ lam₀ := C.domIota_down hlam hlam₀_lt.le
          have hg_lt_lam₀ : ∀ z ∈ C.phi ξ '' (X₀ ∪ Y'), g z < lam₀ := by
            intro z hz
            rcases hsub_AX hz with hz' | hz'
            · rw [hg_fix z hz']; exact (hAX_lt z hz').trans_le hσ_le_lam₀
            · exact (hg_lt z hz').trans_le hσ_le_lam₀
          rcases C.lemma_3_2_part1 hξ hlam₀_dom (IH lam₀ hlam₀_lt hlam₀_dom)
              hZ_ge hZ_phi (hX₀_closed_κα.union hY'κα) (Or.inl (Or.inl rfl))
              (hg_cov.mono hsub_AX) (hg_fix 0 (Or.inl rfl)) hg_lt_lam₀ with
            ⟨g', hg'_cov, _, _, hg'_eq⟩
          have hg'_fix_X₀ : ∀ μ ∈ X₀, g' μ = μ := by
            intro μ hμ
            have heq := hg'_eq μ 0 (hX₀_dvd μ hμ) C.κα_pos (by simpa using (Or.inl hμ : μ ∈ X₀ ∪ Y'))
            simp only [add_zero] at heq
            rw [heq]
            have hphi_mem : C.phi ξ μ ∈ A_X := by
              rcases hμ with rfl | ⟨hμX, hw⟩
              · rw [C.phi_ν]; exact Or.inl rfl
              · exact Or.inr ⟨μ, ⟨hμX, hX₀_ge μ (Or.inr ⟨hμX, hw⟩)⟩, rfl⟩
            rw [hg_fix (C.phi ξ μ) hphi_mem]
            exact (C.iota_phi_of_dvd hξ (hX₀_ge μ hμ) (hX₀_dvd μ hμ)).1
          have hg'_Y_lt : ∀ y ∈ Y', g' y < C.iota ξ σ := by
            intro y hy
            set μ := C.κ C.α * (y / C.κ C.α)
            set χ := y % C.κ C.α
            have hχ : χ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
            have hy_eq : y = μ + χ := (Ordinal.div_add_mod y (C.κ C.α)).symm
            have hμY : μ ∈ Y' := hY'κα y hy
            have heq : g' y = C.iota ξ (g (C.phi ξ μ)) + χ := by
              rw [hy_eq]; exact hg'_eq μ χ (dvd_mul_right _ _) hχ (Or.inr (hy_eq ▸ hy))
            rw [heq]
            have hμ_dvd : C.α ∣ C.phi ξ μ :=
              (C.iota_phi_of_dvd hξ (hZ_ge μ (Or.inr hμY)) (dvd_mul_right _ _)).2
            have hg_dvd : C.α ∣ g (C.phi ξ μ) :=
              hg_cov.1.2.1 (C.phi ξ μ) (Or.inr ⟨μ, hμY, rfl⟩) hμ_dvd
            rcases C.iota_dvd_of_dvd hξ hg_dvd with ⟨dg, hdg⟩
            rcases hi_σ_dvd with ⟨d', hd'⟩
            have hilt : C.iota ξ (g (C.phi ξ μ)) < C.iota ξ σ :=
              C.iota_strictMono ξ (hg_lt (C.phi ξ μ) ⟨μ, hμY, rfl⟩)
            rw [hdg, hd'] at hilt ⊢
            exact C.κα_indecomp.add_lt_mul_of_lt
              ((Ordinal.isNormal_mul_right C.κα_pos).strictMono.lt_iff_lt.1 hilt) hχ
          have hg'_Y_gt_X : ∀ x ∈ X', ∀ y ∈ Y', x < g' y := by
            intro x hx y hy
            by_cases hxν : x < C.ν ξ
            · have hν_le : C.ν ξ ≤ g' y := by
                rw [← hg'_fix_X₀ (C.ν ξ) (Or.inl rfl)]
                have hν_lt_y : C.ν ξ < y :=
                  (by rw [← C.iota_zero]; exact C.iota_strictMono ξ (Order.one_le_iff_pos.1 h1) :
                    C.ν ξ < C.iota ξ σ).trans_le (hY'int y hy).1
                exact (hg'_cov.1.1 (Or.inl (Or.inl rfl)) (Or.inr hy) hν_lt_y).le
              exact hxν.trans_le hν_le
            · push Not at hxν
              set μ := C.κ C.α * (y / C.κ C.α)
              set χ := y % C.κ C.α
              have hχ : χ < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
              have hy_eq : y = μ + χ := (Ordinal.div_add_mod y (C.κ C.α)).symm
              have hμY : μ ∈ Y' := hY'κα y hy
              have heq : g' y = C.iota ξ (g (C.phi ξ μ)) + χ := by
                rw [hy_eq]; exact hg'_eq μ χ (dvd_mul_right _ _) hχ (Or.inr (hy_eq ▸ hy))
              have hphi_lt : C.phi ξ x < g (C.phi ξ μ) := by
                have hx_mem : C.phi ξ x ∈ A_X := Or.inr ⟨x, ⟨hx, hxν⟩, rfl⟩
                have hμ_mem : C.phi ξ μ ∈ A_Y := ⟨μ, hμY, rfl⟩
                rw [← hg_fix (C.phi ξ x) hx_mem]
                exact hg_cov.1.1 (Or.inl hx_mem) (Or.inr hμ_mem)
                  ((hAX_lt _ hx_mem).trans_le (hAY_int _ hμ_mem).1)
              have hx_lt_i : x < C.iota ξ (g (C.phi ξ μ)) := by
                by_contra! hge
                exact hphi_lt.not_ge (by
                  have := C.phi_mono (C.ν_le_iota ξ _) hge; rwa [C.phi_iota] at this)
              exact hx_lt_i.trans_le (heq ▸ le_self_add)
          have hX₀_sub : X₀ ⊆ X' ∪ {C.ν ξ} := by
            intro μ hμ; rcases hμ with rfl | ⟨hμX, _⟩; exacts [Or.inr rfl, Or.inl hμX]
          rcases C.cover_extend_R hX₀_sub (fun x hx h2 => Or.inr ⟨hx, h2⟩) hX'lt
              hg'_cov hg'_fix_X₀ hg'_Y_gt_X hg'_Y_lt with
            ⟨f, hf_cov, hf_fix, hf_Y⟩
          refine ⟨f, hf_cov.mono (Set.union_subset_union (C.subset_kaClosure X) (C.subset_kaClosure Y)),
            fun x hx => hf_fix x (C.subset_kaClosure X hx),
            fun y hy => hf_Y y (C.subset_kaClosure Y hy) ▸ hg'_Y_lt y (C.subset_kaClosure Y hy), ?_⟩
          intro y hy hy1
          have hy' : y ∈ Y' := C.subset_kaClosure Y hy
          -- Since `y ≤^ρ_1 ι_ξ(lam)` and `κ α ∣ ι_ξ(lam)`, `κ α ∣ y`!
          have hy_dvd : C.κ C.α ∣ y := by
            by_contra hndvd
            have hrem_pos : 0 < y % C.κ C.α := pos_iff_ne_zero.2 fun h0 =>
              hndvd (dvd_iff_mod_eq_zero.2 h0)
            have hrem_lt : y % C.κ C.α < C.κ C.α := Ordinal.mod_lt y C.κα_pos.ne'
            rcases hi_lam_dvd with ⟨d_lam, hd_lam⟩
            exact C.rtsi_small_to_mul_false (y / C.κ C.α) d_lam (y % C.κ C.α) 1 (Or.inl rfl)
              hrem_pos hrem_lt (by rw [Ordinal.div_add_mod, ← hd_lam]; exact (hYint y hy).2)
              (by rw [Ordinal.div_add_mod, ← hd_lam]; exact hy1)
          have hfy : f y = C.iota ξ (g (C.phi ξ y)) := by
            rw [hf_Y y hy']
            have heq := hg'_eq y 0 hy_dvd C.κα_pos (by simpa using (Or.inr hy' : y ∈ X₀ ∪ Y'))
            simpa using heq
          have hy_ge : C.ν ξ ≤ y := (C.ν_le_iota ξ σ).trans (hYint y hy).1
          have hiy : C.iota ξ (C.phi ξ y) = y := (C.iota_phi_of_dvd hξ hy_ge hy_dvd).1
          have hphi_pos : 1 ≤ C.phi ξ y :=
            h1.trans (hAY_int (C.phi ξ y) ⟨y, hy', rfl⟩).1
          have hphi_A1 : C.leA 1 (C.phi ξ y) lam :=
            (h1_all (C.phi ξ y) lam hphi_pos (hY'_phi_lt y hy').le le_rfl).2 (hiy.symm ▸ hy1)
          have hg_A1 : C.leA 1 (g (C.phi ξ y)) σ := hg_le1 (C.phi ξ y) ⟨y, hy', rfl⟩ hphi_A1
          have hg_pos : 1 ≤ g (C.phi ξ y) := by
            rw [Order.one_le_iff_pos, ← hg_fix 0 (Or.inl rfl)]
            exact hg_cov.1.1 (Or.inl (Or.inl rfl)) (Or.inr ⟨y, hy', rfl⟩)
              (Order.one_le_iff_pos.1 hphi_pos)
          rw [hfy]
          exact (h1_all (g (C.phi ξ y)) σ hg_pos (hg_lt _ ⟨y, hy', rfl⟩).le hlt.le).1 hg_A1
        · -- `(⇐)` Assume `ι_ξ(σ) ≤^ρ_2 ι_ξ(lam)`
          intro hR2
          rw [C.leA2_iff_down_up hlt]
          refine ⟨?_, C.leA2_up_of_leR2 hξ h1 hlt hlam hIH_strict hR2⟩
          -- First show `α ∣ σ` and `α ∣ lam`
          have hσ_A1 : C.leA 1 σ lam :=
            (h1_all σ lam h1 hlt.le le_rfl).2 (C.leR_two_to_one hR2)
          have hσ_dvd : C.α ∣ σ := C.leA_div_left hlt hσ_A1
          have hlam_dvd : C.α ∣ lam := by
            by_contra hndvd
            have hr_pos : 0 < lam % C.α := pos_iff_ne_zero.2 fun h0 =>
              hndvd (dvd_iff_mod_eq_zero.2 h0)
            have hr_lt : lam % C.α < C.α := Ordinal.mod_lt lam C.α_pos.ne'
            have hκr_pos : 0 < C.κ (lam % C.α) := by
              rw [← C.κ_zero]; exact C.κ_strictMono hr_pos
            have hκr_lt : C.κ (lam % C.α) < C.κ C.α := C.κ_strictMono hr_lt
            rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
            have hi_lam : C.iota ξ lam = C.κ C.α * (qν + lam / C.α) + C.κ (lam % C.α) := by
              unfold iota; rw [hqν, ← mul_add]
            have hσ_le_base : C.iota ξ σ ≤ C.κ C.α * (qν + lam / C.α) := by
              rcases hσ_dvd with ⟨qσ, hqσ⟩
              rw [hqσ, C.iota_mul ξ qσ, hqν, ← mul_add]
              have hqle : qσ ≤ lam / C.α := (Ordinal.mul_le_iff_le_div C.α_pos.ne').1 (hqσ ▸ hlt.le)
              exact mul_le_mul_right (add_le_add_right hqle _) _
            exact C.rtsi_no_leR2_into_small (qν + lam / C.α) (C.iota ξ σ) (C.κ (lam % C.α))
              hσ_le_base hκr_pos hκr_lt (hi_lam ▸ hR2)
          have hi_σ_dvd : C.κ C.α ∣ C.iota ξ σ := C.iota_dvd_of_dvd hξ hσ_dvd
          have hlam_lim : IsSuccLimit lam :=
            C.isSuccLimit_of_dvd_α ((Order.one_le_iff_pos.1 h1).trans hlt) hlam_dvd
          -- Prove `leA2_down σ lam`
          rw [C.leA2_down_iff hlt]
          intro X Y hXfin hYfin hXα hYα hXlt hYint
          let X₀ : Set O := {0} ∪ {u ∈ X | ∃ v ∈ Y, C.leA 2 u v}
          have hX₀_dvd : ∀ u ∈ X₀, C.α ∣ u := by
            intro u hu
            rcases hu with rfl | ⟨huX, v, hvY, h2⟩
            · exact dvd_zero C.α
            · exact C.leA_div_left ((hXlt u huX).trans_le (hYint v hvY).1) (C.leA_two_to_one h2)
          have hX₀_α : IsClosed C.α X₀ := IsClosed.of_dvd C.α_pos hX₀_dvd
          have hX₀_fin : X₀.Finite :=
            (Set.finite_singleton 0).union (hXfin.subset fun _ h => h.1)
          have hX₀_lt : ∀ u ∈ X₀, u < σ := by
            intro u hu
            rcases hu with rfl | ⟨huX, _⟩
            · exact Order.one_le_iff_pos.1 h1
            · exact hXlt u huX
          -- Pick `lam₀ < lam` with `σ ≤ lam₀` and `∀ y ∈ Y, y ≤ lam₀`
          have hex_lam₀ : ∃ lam₀ < lam, σ ≤ lam₀ ∧ ∀ y ∈ Y, y ≤ lam₀ := by
            rcases Y.eq_empty_or_nonempty with hYempty | hYne
            · exact ⟨σ, hlt, le_rfl, fun y hy => by rw [hYempty] at hy; exact False.elim hy⟩
            · rcases hYfin.toFinset.exists_max_image id
                  (by rcases hYne with ⟨y, hy⟩; exact ⟨y, hYfin.mem_toFinset.2 hy⟩) with ⟨m, hm, hmax⟩
              have hmY : m ∈ Y := hYfin.mem_toFinset.1 hm
              exact ⟨m, (hYint m hmY).2, (hYint m hmY).1,
                fun y hy => hmax y (hYfin.mem_toFinset.2 hy)⟩
          rcases hex_lam₀ with ⟨lam₀, hlam₀_lt, hσ_le_lam₀, hY_le_lam₀⟩
          have hlam₀1_lt : lam₀ + 1 < lam := by
            have := hlam_lim.succ_lt hlam₀_lt
            rwa [Order.succ_eq_add_one] at this
          have hiX₀_loc : C.LocIncomp (C.iota ξ '' X₀) :=
            C.LocIncomp_of_dvd fun _ ⟨u, hu, h⟩ => h ▸ C.iota_dvd_of_dvd hξ (hX₀_dvd u hu)
          have hμ₂_dvd : C.κ C.α ∣ C.ν ξ + C.κ C.α * (lam₀ / C.α) :=
            add_dvd_of_dvd (C.ν_dvd ξ hξ) (dvd_mul_right _ _)
          have hμ₁_le_μ₂ : C.iota ξ σ ≤ C.ν ξ + C.κ C.α * (lam₀ / C.α) := by
            rcases hσ_dvd with ⟨qσ, hqσ⟩
            rw [hqσ, C.iota_mul ξ qσ]
            have hqle : qσ ≤ lam₀ / C.α := (Ordinal.mul_le_iff_le_div C.α_pos.ne').1 (hqσ ▸ hσ_le_lam₀)
            exact add_le_add_right (mul_le_mul_right hqle _) _
          have hmod1_lt : lam₀ % C.α + 1 < C.α := C.α_indecomp.add_lt (Ordinal.mod_lt lam₀ C.α_pos.ne')
            (by have : (1 : O) ≤ C.ρ := Order.one_le_iff_pos.2 C.ρ_pos; exact this.trans_lt C.ρ_lt_α)
          rcases C.LocIncomp_exists_in_interval (hYfin.image (C.iota ξ))
              hi_σ_dvd hμ₂_dvd hμ₁_le_μ₂ hmod1_lt
              (fun z ⟨y, hy, hz⟩ => hz ▸ ⟨(C.iota_strictMono ξ).monotone (hYint y hy).1,
                by rw [← C.iota_succ]; exact C.iota_strictMono ξ (Order.lt_add_one_iff.2 (hY_le_lam₀ y hy))⟩) with
            ⟨Ystar, hYstar_fin, hYstar_loc, hYstar_sub, hYstar_int⟩
          let rClose : Set O → Set O := fun S => S ∪ (fun z => C.ρ * (z / C.ρ)) '' S
          have hrClose_fin : ∀ {S : Set O}, S.Finite → (rClose S).Finite := fun hS =>
            hS.union (hS.image _)
          have hrClose_ρ : ∀ (S : Set O), IsClosed C.ρ (rClose S) := by
            intro S z hz
            rcases hz with hz | ⟨w, hw, rfl⟩
            · exact Or.inr ⟨z, hz, rfl⟩
            · have hdiv : C.ρ * (w / C.ρ) / C.ρ = w / C.ρ := by
                simpa using mul_add_div_eq C.ρ_pos C.ρ_pos (δ := w / C.ρ)
              rw [hdiv]; exact Or.inr ⟨w, hw, rfl⟩
          let RX : Set O := rClose (C.iota ξ '' (X₀ ∪ X))
          let RY : Set O := rClose Ystar
          have hRX_lt : ∀ z ∈ RX, z < C.iota ξ σ := by
            intro z hz
            have h0 : ∀ w ∈ C.iota ξ '' (X₀ ∪ X), w < C.iota ξ σ := by
              rintro w ⟨u, hu | hu, rfl⟩
              · exact C.iota_strictMono ξ (hX₀_lt u hu)
              · exact C.iota_strictMono ξ (hXlt u hu)
            rcases hz with hz | ⟨w, hw, rfl⟩
            · exact h0 z hz
            · exact (Ordinal.mul_div_le w C.ρ).trans_lt (h0 w hw)
          have hRY_int : ∀ z ∈ RY, C.iota ξ σ ≤ z ∧ z < C.iota ξ lam := by
            intro z hz
            have h0 : ∀ w ∈ Ystar, C.iota ξ σ ≤ w ∧ w < C.iota ξ lam := fun w hw => by
              have h1' := hYstar_int w hw
              rw [← C.iota_succ] at h1'
              exact ⟨h1'.1, h1'.2.trans (C.iota_strictMono ξ hlam₀1_lt)⟩
            rcases hz with hz | ⟨w, hw, rfl⟩
            · exact h0 z hz
            · refine ⟨?_, (Ordinal.mul_div_le w C.ρ).trans_lt (h0 w hw).2⟩
              rcases dvd_trans C.ρ_dvd_κα hi_σ_dvd with ⟨q, hq⟩
              rw [hq]
              exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq ▸ (h0 w hw).1)) _
          have hR2_down : C.leR2_down (C.iota ξ σ) (C.iota ξ lam) :=
            ((C.leR2_iff_down_up hi_lt).1 hR2).1
          rcases (C.leR2_down_iff hi_lt).1 hR2_down RX RY
              (hrClose_fin ((hX₀_fin.union hXfin).image _)) (hrClose_fin hYstar_fin)
              (hrClose_ρ _) (hrClose_ρ _) hRX_lt hRY_int with
            ⟨h, hh_cov, hh_fix, hh_lt, hh_le1⟩
          -- Apply `lemma_3_2_part2` at `lam₀ < lam`
          let Zstar : Set O := C.iota ξ '' X₀ ∪ Ystar
          have hZstar_sub_dom : Zstar ⊆ RX ∪ RY := by
            intro z hz
            rcases hz with ⟨u, hu, rfl⟩ | hz
            · exact Or.inl (Or.inl ⟨u, Or.inl hu, rfl⟩)
            · exact Or.inr (Or.inl hz)
          have hZstar_J : ∀ y ∈ Zstar, C.inJ ξ y := by
            intro y hy
            have hy_ge : C.ν ξ ≤ y := by
              rcases hy with ⟨u, _, rfl⟩ | hy
              · exact C.ν_le_iota ξ u
              · exact (C.ν_le_iota ξ σ).trans (hYstar_int y hy).1
            have hy_lt : y < C.iota ξ lam := by
              rcases hy with ⟨u, hu, rfl⟩ | hy
              · exact (C.iota_strictMono ξ (hX₀_lt u hu)).trans hi_lt
              · have h1' := (hYstar_int y hy).2; rw [← C.iota_succ] at h1'
                exact h1'.trans (C.iota_strictMono ξ hlam₀1_lt)
            exact C.inJ_of_lt_inJbar hξ hlam hy_ge hy_lt
          have hh_J : ∀ y ∈ Zstar, C.inJ ξ (h y) := by
            intro y hy
            have hhy_ge : C.ν ξ ≤ h y := by
              have hν_mem : C.ν ξ ∈ Zstar := Or.inl ⟨0, Or.inl rfl, C.iota_zero ξ⟩
              have hν_fix : h (C.ν ξ) = C.ν ξ :=
                hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩)
              rw [← hν_fix]
              exact hh_cov.1.1.monotoneOn (hZstar_sub_dom hν_mem) (hZstar_sub_dom hy)
                (C.inJbar_ge (C.inJ_to_bar (hZstar_J y hy)))
            have hhy_lt : h y < C.iota ξ lam := by
              rcases hy with ⟨u, hu, rfl⟩ | hy
              · rw [hh_fix (C.iota ξ u) (Or.inl ⟨u, Or.inl hu, rfl⟩)]
                exact (C.iota_strictMono ξ (hX₀_lt u hu)).trans hi_lt
              · exact (hh_lt y (Or.inl hy)).trans hi_lt
            exact C.inJ_of_lt_inJbar hξ hlam hhy_ge hhy_lt
          have hh_phi : ∀ y ∈ Zstar, C.phi ξ (h y) ≤ lam₀ := by
            intro y hy
            have hhy_lt : h y < C.iota ξ (lam₀ + 1) := by
              rcases hy with ⟨u, hu, rfl⟩ | hy
              · rw [hh_fix (C.iota ξ u) (Or.inl ⟨u, Or.inl hu, rfl⟩)]
                exact C.iota_strictMono ξ ((hX₀_lt u hu).trans_le (hσ_le_lam₀.trans (Order.le_succ lam₀)))
              · exact (hh_lt y (Or.inl hy)).trans
                  (C.iota_strictMono ξ (Order.lt_add_one_iff.2 hσ_le_lam₀))
            exact C.phi_le_of_lt_iota_succ (C.inJbar_ge (C.inJ_to_bar (hh_J y hy))) hhy_lt
          have hZ_le : ∀ x ∈ X₀ ∪ Y, x ≤ lam₀ := by
            intro x hx
            rcases hx with hx | hx
            · exact (hX₀_lt x hx).le.trans hσ_le_lam₀
            · exact hY_le_lam₀ x hx
          have hZ_sub_Zstar : C.iota ξ '' (X₀ ∪ Y) ⊆ Zstar := by
            rintro _ ⟨u, hu | hu, rfl⟩
            · exact Or.inl ⟨u, hu, rfl⟩
            · exact Or.inr (hYstar_sub ⟨u, hu, rfl⟩)
          have hlam₀_dom : C.domIota ξ lam₀ := C.domIota_down hlam hlam₀_lt.le
          rcases C.lemma_3_2_part2 hξ (IH lam₀ hlam₀_lt hlam₀_dom) hZ_le (hX₀_α.union hYα)
              (Or.inl (Or.inl rfl)) (C.LocIncomp_union hiX₀_loc hYstar_loc) hZ_sub_Zstar hZstar_J
              (hh_cov.mono hZstar_sub_dom)
              (hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩))
              hh_J hh_phi with
            ⟨h', hh'_cov, _, hh'_claim, hh'_eq⟩
          have hh'_fix_X₀ : ∀ u ∈ X₀, h' u = u := by
            intro u hu
            have heq := hh'_eq u 0 (hX₀_dvd u hu) C.α_pos (by simpa using (Or.inl hu : u ∈ X₀ ∪ Y))
            simp only [add_zero] at heq
            rw [heq, hh_fix (C.iota ξ u) (Or.inl ⟨u, Or.inl hu, rfl⟩), C.phi_iota]
          have hh'_Y_lt : ∀ y ∈ Y, h' y < σ := by
            intro y hy
            have h1' := hh'_claim y (Or.inr hy)
            have hhy_lt : h (C.iota ξ y) < C.iota ξ σ :=
              hh_lt (C.iota ξ y) (Or.inl (hYstar_sub ⟨y, hy, rfl⟩))
            have hhy_ge : C.ν ξ ≤ h (C.iota ξ y) :=
              C.inJbar_ge (C.inJ_to_bar (hh_J _ (Or.inr (hYstar_sub ⟨y, hy, rfl⟩))))
            have hphi_lt : C.phi ξ (h (C.iota ξ y)) < σ := by
              by_contra! hge
              have hle_i := (C.iota_strictMono ξ).monotone hge
              set z := h (C.iota ξ y)
              set μ := C.κ C.α * (z / C.κ C.α)
              set χ := z % C.κ C.α
              have hχ : χ < C.κ C.α := Ordinal.mod_lt z C.κα_pos.ne'
              have hμ_ge : C.ν ξ ≤ μ := by
                rcases C.ν_dvd ξ hξ with ⟨qν, hqν⟩
                have hle2 : C.κ C.α * qν ≤ z := hqν ▸ hhy_ge
                rw [hqν]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.κα_pos.ne').1 hle2) _
              have hphi_z : C.phi ξ z = C.phi ξ μ + C.index χ := by
                have hz_eq : z = μ + χ := (Ordinal.div_add_mod z (C.κ C.α)).symm
                rw [hz_eq, C.phi_add_small hξ hμ_ge (dvd_mul_right _ _) hχ]
              rcases (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).2 with ⟨d, hd⟩
              have hle_z : C.iota ξ (C.phi ξ z) ≤ z := by
                rw [hphi_z, hd, C.iota_mul_add_eq_iota_add ξ d (C.index χ) (C.index_lt χ hχ),
                  ← hd, (C.iota_phi_of_dvd hξ hμ_ge (dvd_mul_right _ _)).1]
                calc μ + C.κ (C.index χ) ≤ μ + χ := add_le_add_right (C.κ_index_le χ hχ) _
                  _ = z := Ordinal.div_add_mod z (C.κ C.α)
              exact hhy_lt.not_ge (hle_i.trans hle_z)
            exact h1'.trans_lt hphi_lt
          have hh'_Y_gt_X : ∀ x ∈ X, ∀ y ∈ Y, x < h' y := by
            intro x hx y hy
            set u := C.α * (y / C.α)
            set γ := y % C.α
            have hγ : γ < C.α := Ordinal.mod_lt y C.α_pos.ne'
            have hy_eq : y = u + γ := (Ordinal.div_add_mod y C.α).symm
            have huY : u ∈ Y := hYα y hy
            have heq : h' y = C.phi ξ (h (C.iota ξ u)) + γ := by
              rw [hy_eq]; exact hh'_eq u γ (dvd_mul_right _ _) hγ (Or.inr (hy_eq ▸ hy))
            have hix_lt_hu : C.iota ξ x < h (C.iota ξ u) := by
              have hx_mem : C.iota ξ x ∈ RX := Or.inl ⟨x, Or.inr hx, rfl⟩
              have hu_mem : C.iota ξ u ∈ RY := Or.inl (hYstar_sub ⟨u, huY, rfl⟩)
              rw [← hh_fix (C.iota ξ x) hx_mem]
              exact hh_cov.1.1 (Or.inl hx_mem) (Or.inr hu_mem)
                (C.iota_strictMono ξ ((hXlt x hx).trans_le (hYint u huY).1))
            have hx_lt_phi : x < C.phi ξ (h (C.iota ξ u)) := by
              have hu_mem := hYstar_sub ⟨u, huY, rfl⟩
              have hhh_ge : C.ν ξ ≤ h (C.iota ξ u) :=
                C.inJbar_ge (C.inJ_to_bar (hh_J _ (Or.inr hu_mem)))
              have hhh_dvd : C.κ C.α ∣ h (C.iota ξ u) := by
                have hν_mem : C.ν ξ ∈ Zstar := Or.inl ⟨0, Or.inl rfl, C.iota_zero ξ⟩
                have h2 : C.leR 2 (C.ν ξ) (C.iota ξ u) :=
                  (C.ν_leR2_iff_dvd hξ (hZstar_J _ (Or.inr hu_mem))).2
                    (C.iota_dvd_of_dvd hξ (dvd_mul_right _ _))
                have h2' : C.leR 2 (C.ν ξ) (h (C.iota ξ u)) := by
                  rw [← hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩)]
                  exact hh_cov.2 2 (Or.inr rfl) (C.ν ξ) (hZstar_sub_dom hν_mem)
                    (C.iota ξ u) (hZstar_sub_dom (Or.inr hu_mem)) h2
                exact (C.ν_leR2_iff_dvd hξ (hh_J _ (Or.inr hu_mem))).1 h2'
              by_contra! hge
              have hi_le := (C.iota_strictMono ξ).monotone hge
              rw [(C.iota_phi_of_dvd hξ hhh_ge hhh_dvd).1] at hi_le
              exact hix_lt_hu.not_ge hi_le
            exact hx_lt_phi.trans_le (heq ▸ le_self_add)
          have hX₀_sub : X₀ ⊆ X ∪ {0} := by
            intro u hu; rcases hu with rfl | ⟨huX, _⟩; exacts [Or.inr rfl, Or.inl huX]
          rcases C.cover_extend_A hX₀_sub (fun x hx h2 => Or.inr ⟨hx, h2⟩) hXlt
              hh'_cov hh'_fix_X₀ hh'_Y_gt_X hh'_Y_lt with
            ⟨f, hf_cov, hf_fix, hf_Y⟩
          refine ⟨f, hf_cov, hf_fix, fun y hy => hf_Y y hy ▸ hh'_Y_lt y hy, ?_⟩
          intro y hy hy1
          have hy_dvd : C.α ∣ y := C.leA_div_left (hYint y hy).2 hy1
          have hfy : f y = C.phi ξ (h (C.iota ξ y)) := by
            rw [hf_Y y hy]
            have heq := hh'_eq y 0 hy_dvd C.α_pos (by simpa using (Or.inr hy : y ∈ X₀ ∪ Y))
            simpa using heq
          have hy_pos : 1 ≤ y := h1.trans (hYint y hy).1
          have hiy_R1 : C.leR 1 (C.iota ξ y) (C.iota ξ lam) :=
            (h1_all y lam hy_pos (hYint y hy).2.le le_rfl).1 hy1
          have hhy_R1 : C.leR 1 (h (C.iota ξ y)) (C.iota ξ σ) :=
            hh_le1 (C.iota ξ y) (Or.inl (hYstar_sub ⟨y, hy, rfl⟩)) hiy_R1
          have hy_mem := hYstar_sub ⟨y, hy, rfl⟩
          have hhy_ge : C.ν ξ ≤ h (C.iota ξ y) :=
            C.inJbar_ge (C.inJ_to_bar (hh_J _ (Or.inr hy_mem)))
          have hhy_dvd : C.κ C.α ∣ h (C.iota ξ y) := by
            have hν_mem : C.ν ξ ∈ Zstar := Or.inl ⟨0, Or.inl rfl, C.iota_zero ξ⟩
            have h2 : C.leR 2 (C.ν ξ) (C.iota ξ y) :=
              (C.ν_leR2_iff_dvd hξ (hZstar_J _ (Or.inr hy_mem))).2 (C.iota_dvd_of_dvd hξ hy_dvd)
            have h2' : C.leR 2 (C.ν ξ) (h (C.iota ξ y)) := by
              rw [← hh_fix (C.ν ξ) (Or.inl ⟨0, Or.inl (Or.inl rfl), C.iota_zero ξ⟩)]
              exact hh_cov.2 2 (Or.inr rfl) (C.ν ξ) (hZstar_sub_dom hν_mem)
                (C.iota ξ y) (hZstar_sub_dom (Or.inr hy_mem)) h2
            exact (C.ν_leR2_iff_dvd hξ (hh_J _ (Or.inr hy_mem))).1 h2'
          have hfy_pos : 1 ≤ f y := by
            rw [Order.one_le_iff_pos, hf_Y y hy, ← hh'_fix_X₀ 0 (Or.inl rfl)]
            exact hh'_cov.1.1 (Or.inl (Or.inl rfl)) (Or.inr hy) (Order.one_le_iff_pos.1 hy_pos)
          have hify : C.iota ξ (f y) = h (C.iota ξ y) := by
            rw [hfy]; exact (C.iota_phi_of_dvd hξ hhy_ge hhy_dvd).1
          exact (h1_all (f y) σ hfy_pos (hf_Y y hy ▸ hh'_Y_lt y hy).le hlt.le).2 (hify.symm ▸ hhy_R1)
    · exact IH τ hτlt (C.domIota_down hlam hτlt.le) σ τ h1 hle le_rfl 2 (Or.inr rfl)

/-- **Chain-length reduction corollary** (Carlson Part II Abstract):
For any `ξ < θ₂`, `ι_ξ` maps strict `≤^α_k`-chains of length `n` in `[1, lam]` (with
`lam ∈ dom(ι_ξ)`) to strict `≤^ρ_k`-chains of length `n` in `[ι_ξ(1), ι_ξ(lam)]`, and
conversely. -/
theorem order_reduction_chain_length {ξ lam : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlam : C.domIota ξ lam) (k : ℕ) (hk : k = 1 ∨ k = 2) {n : ℕ} (c : Fin n → O)
    (hc_ge : ∀ i, 1 ≤ c i) (hc_le : ∀ i, c i ≤ lam) :
    (∀ i j : Fin n, i < j → c i < c j ∧ C.leA k (c i) (c j)) ↔
      (∀ i j : Fin n, i < j →
        C.iota ξ (c i) < C.iota ξ (c j) ∧ C.leR k (C.iota ξ (c i)) (C.iota ξ (c j))) := by
  have hRed := C.order_reduction_theorem hξ hlam
  constructor
  · intro h i j hij
    obtain ⟨hlt, hleA⟩ := h i j hij
    exact ⟨C.iota_strictMono ξ hlt,
      (hRed (c i) (c j) (hc_ge i) hlt.le (hc_le j) k hk).1 hleA⟩
  · intro h i j hij
    obtain ⟨hlt, hleR⟩ := h i j hij
    have hlt' : c i < c j := (C.iota_strictMono ξ).lt_iff_lt.1 hlt
    exact ⟨hlt', (hRed (c i) (c j) (hc_ge i) hlt'.le (hc_le j) k hk).2 hleR⟩

end CarlsonPart2Context


/-! ### 4. Carlson §4: Lemmas 4.1–4.3 and the Second Recurrence Theorem for `≤₂` (Theorem 4.4) -/

namespace CarlsonPart2Context

variable (C : CarlsonPart2Context)

/-- `x` is a successor multiple of `σ`, i.e., `x = σ * (d + 1)` for some `d`. -/
def IsSuccMul (σ x : O) : Prop := ∃ d : O, x = σ * (d + 1)

/-- `m` is the maximum element of `I^α_β`. -/
def IsMaxIA (β m : O) : Prop := C.inIA β m ∧ ∀ x, C.inIA β x → x ≤ m

/-- `m` is the maximum element of `dom(ι_ξ)`. -/
def IsMaxDomIota (ξ m : O) : Prop := C.domIota ξ m ∧ ∀ x, C.domIota ξ x → x ≤ m

/-- Every positive ordinal can be written as `ζ + ω ^ η` with `ω ^ η ≤ ξ`. -/
theorem exists_add_opow_of_pos (ξ : O) : 0 < ξ → ∃ ζ η : O, ξ = ζ + ω ^ η ∧ ω ^ η ≤ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ
    set e := Ordinal.log ω ξ
    have he_le : ω ^ e ≤ ξ := Ordinal.opow_log_le_self ω hξ.ne'
    have he_pos : 0 < ω ^ e := Ordinal.opow_pos e Ordinal.omega0_pos
    set q := ξ / ω ^ e
    set r := ξ % ω ^ e
    have hξ_eq : ω ^ e * q + r = ξ := Ordinal.div_add_mod ξ (ω ^ e)
    have hr_lt_e : r < ω ^ e := Ordinal.mod_lt ξ he_pos.ne'
    have hq_pos : 0 < q := by
      rw [pos_iff_ne_zero]; intro hq0
      have : ξ = r := by rw [← hξ_eq, hq0, mul_zero, zero_add]
      exact hr_lt_e.not_ge (this ▸ he_le)
    have hq_lt_ω : q < ω := by
      have h1 : ξ < ω ^ (e + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 ξ
      rw [← Order.succ_eq_add_one, Ordinal.opow_succ] at h1
      exact (Ordinal.lt_mul_iff_div_lt he_pos.ne').1 h1
    by_cases hr : r = 0
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hq_lt_ω
      cases n with
      | zero => exact absurd (hn ▸ hq_pos) (lt_irrefl 0)
      | succ k =>
        refine ⟨ω ^ e * (k : O), e, ?_, he_le⟩
        rw [← hξ_eq, hr, add_zero, hn, Nat.cast_succ, mul_add_one]
    · have hr_pos : 0 < r := pos_iff_ne_zero.2 hr
      have hr_lt : r < ξ := hr_lt_e.trans_le he_le
      obtain ⟨ζ', η, hr_eq, hle'⟩ := ih r hr_lt hr_pos
      refine ⟨ω ^ e * q + ζ', η, ?_, hle'.trans hr_lt.le⟩
      rw [add_assoc, ← hr_eq, hξ_eq]

theorem opow_omega_add_indecomp (η : O) : AddIndecomp (ω ^ η) := by
  refine ⟨Ordinal.opow_pos η Ordinal.omega0_pos, ?_⟩
  intro x hx y hy
  exact Ordinal.isPrincipal_add_omega0_opow η hx hy

theorem isSuccLimit_of_addIndecomp {σ : O} (hσ : AddIndecomp σ) (hω : ω ≤ σ) :
    Order.IsSuccLimit σ := by
  refine ⟨(Ordinal.omega0_pos.trans_le hω).ne', fun a ha => ?_⟩
  rw [Order.succ_eq_add_one]
  exact hσ.2 a ha 1 ((Ordinal.natCast_lt_omega0 1).trans_le hω)

theorem isSuccLimit_add_left {a b : O} (hb : Order.IsSuccLimit b) :
    Order.IsSuccLimit (a + b) := by
  refine ⟨(hb.pos.trans_le le_add_self).ne', fun x hx => ?_⟩
  by_cases hax : a ≤ x
  · rw [← Ordinal.add_sub_cancel_of_le hax, Order.succ_eq_add_one, add_assoc]
    have hlt : x - a < b := (add_lt_add_iff_left a).1 (by rwa [Ordinal.add_sub_cancel_of_le hax])
    exact add_lt_add_right (hb.succ_lt hlt) a
  · have hlt : x < a := lt_of_not_ge hax
    exact (Order.succ_le_of_lt hlt).trans_lt (by simpa using add_lt_add_right hb.pos a)

theorem sub_le_of_le_add_ord {a b c : O} (h : a ≤ b + c) : a - b ≤ c := by
  by_cases hba : b ≤ a
  · by_contra! hgt
    exact h.not_gt ((add_lt_add_right hgt b).trans_eq (Ordinal.add_sub_cancel_of_le hba))
  · rw [Ordinal.sub_eq_zero_iff_le.2 (le_of_not_ge hba)]; exact zero_le c

theorem sub_le_sub_right_ord {a b c : O} (hab : a ≤ b) : a - c ≤ b - c := by
  by_cases hcb : c ≤ b
  · exact sub_le_of_le_add_ord (hab.trans (Ordinal.add_sub_cancel_of_le hcb).ge)
  · rw [Ordinal.sub_eq_zero_iff_le.2 (hab.trans (le_of_not_ge hcb))]; exact zero_le _

theorem isSuccLimit_opow_omega {η : O} (hη : 0 < η) : Order.IsSuccLimit (ω ^ η) := by
  have h1 : (1 : O) ≤ η := Order.one_le_iff_pos.2 hη
  have hω_le : ω ≤ ω ^ η := by
    calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
      _ ≤ ω ^ η := Ordinal.opow_le_opow_right Ordinal.omega0_pos h1
  exact isSuccLimit_of_addIndecomp (opow_omega_add_indecomp η) hω_le

theorem lt_θ₂_of_le {ξ₁ ξ₂ : O} (h : ξ₁ ≤ ξ₂) (h₂ : (ξ₂ : WithTop O) < C.θ₂) :
    (ξ₁ : WithTop O) < C.θ₂ :=
  lt_of_le_of_lt (WithTop.coe_le_coe.2 h) h₂

theorem succ_lt_θ₂_of_lt_opow {ξ η : O} (hξ : ξ < ω ^ η)
    (hη : ((ω ^ η : O) : WithTop O) < C.θ₂) : ((ξ + 1 : O) : WithTop O) < C.θ₂ := by
  exact C.lt_θ₂_of_le (Order.succ_le_of_lt hξ) hη

theorem two_lt_θ₂ : ((2 : O) : WithTop O) < C.θ₂ := by
  rcases C.θ₂_shape with htop | ⟨θ, hω, _, hθ⟩
  · rw [htop]; exact WithTop.coe_lt_top _
  · rw [hθ, WithTop.coe_lt_coe]
    have h2ω : (2 : O) < ω := Ordinal.natCast_lt_omega0 2
    exact h2ω.trans_le (hω.trans (Order.le_succ θ))

theorem finite_lt_ν_exists {ξ : O} (hξ : (ξ : WithTop O) < C.θ₂) (hlim : Order.IsSuccLimit ξ)
    {X : Set O} (hXf : X.Finite) (hXlt : ∀ x ∈ X, x < C.ν ξ) :
    ∃ η < ξ, ∀ x ∈ X, x < C.ν η := by
  by_cases hne : X.Nonempty
  · have hne' : hXf.toFinset.Nonempty := hXf.toFinset_nonempty.2 hne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image hXf.toFinset id hne'
    have hmX : m ∈ X := hXf.mem_toFinset.1 hm
    obtain ⟨η, hη, hm_lt⟩ := C.ν_limit_sup hξ hlim (hXlt m hmX)
    exact ⟨η, hη, fun x hx => (hmax x (hXf.mem_toFinset.2 hx)).trans_lt hm_lt⟩
  · exact ⟨0, hlim.pos, fun x hx => absurd ⟨x, hx⟩ hne⟩

theorem exists_J_of_lt_ν {ξ x : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hge : C.ν 0 ≤ x) (hlt : x < C.ν ξ) :
    ∃ ξ' < ξ, C.inJ ξ' x := by
  have hex : ∃ ζ : O, ζ ≤ ξ ∧ x < C.ν ζ := ⟨ξ, le_rfl, hlt⟩
  classical
  set ζ := WellFounded.min wellFounded_lt {ζ : O | ζ ≤ ξ ∧ x < C.ν ζ} hex
  have hζ_mem : ζ ≤ ξ ∧ x < C.ν ζ := WellFounded.min_mem _ _ hex
  have hζ_min : ∀ ζ' < ζ, ¬ (ζ' ≤ ξ ∧ x < C.ν ζ') := fun ζ' hlt' hmem =>
    wellFounded_lt.not_lt_min (s := {ζ : O | ζ ≤ ξ ∧ x < C.ν ζ}) hmem hlt'
  have hζ_lt_θ₂ : (ζ : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hζ_mem.1 hξ
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0; subst h0; exact hge.not_gt hζ_mem.2
  have hζ_not_lim : ¬ Order.IsSuccLimit ζ := by
    intro hlim
    obtain ⟨ζ', hζ'lt, hxlt'⟩ := C.ν_limit_sup hζ_lt_θ₂ hlim hζ_mem.2
    exact hζ_min ζ' hζ'lt ⟨hζ'lt.le.trans hζ_mem.1, hxlt'⟩
  rcases Ordinal.zero_or_succ_or_isSuccLimit ζ with rfl | ⟨ξ', rfl⟩ | hlim
  · exact absurd rfl hζ_ne0
  · have hξ'lt : ξ' < ξ := (Order.lt_succ ξ').trans_le hζ_mem.1
    have hge' : C.ν ξ' ≤ x := by
      by_contra! hlt'
      exact hζ_min ξ' (Order.lt_succ ξ') ⟨hξ'lt.le, hlt'⟩
    have hsucc_lt : ((ξ' + 1 : O) : WithTop O) < C.θ₂ := hζ_lt_θ₂
    exact ⟨ξ', hξ'lt, (C.inJ_of_succ_lt hsucc_lt).2 ⟨hge', hζ_mem.2⟩⟩
  · exact absurd hlim hζ_not_lim

theorem dvd_κα_of_leR1_mul {x y : O} (hy : C.κ C.α ∣ y) (hxy : x < y) (h1 : C.leR 1 x y) :
    C.κ C.α ∣ x := by
  rcases hy with ⟨δ₂, rfl⟩
  rw [dvd_iff_mod_eq_zero]
  by_contra hne
  have hpos : 0 < x % C.κ C.α := pos_iff_ne_zero.2 hne
  have hmod : x % C.κ C.α < C.κ C.α := Ordinal.mod_lt x C.κα_pos.ne'
  have hx_eq : C.κ C.α * (x / C.κ C.α) + x % C.κ C.α = x := Ordinal.div_add_mod x (C.κ C.α)
  exact C.rtsi_small_to_mul_false (x / C.κ C.α) δ₂ (x % C.κ C.α) 1 (Or.inl rfl) hpos hmod
    (hx_eq.symm ▸ hxy) (hx_eq.symm ▸ h1)

/-- From the First Recurrence Theorem (`J̄_{ζ + ω^η} ≅_ρ J̄_{ω^η}` via the shift map),
whenever `ζ + ω^η + 1 < θ₂`, the interval lengths agree:
`ν_{ζ + ω^η + 1} - ν_{ζ + ω^η} = ν_{ω^η + 1} - ν_{ω^η}`. -/
theorem inJ_shift_eq_of_first_rec {ζ η : O} (h : ((ζ + ω ^ η + 1 : O) : WithTop O) < C.θ₂) :
    C.ν (ζ + ω ^ η + 1) - C.ν (ζ + ω ^ η) = C.ν (ω ^ η + 1) - C.ν (ω ^ η) := by
  have hlt1 : ((ζ + ω ^ η : O) : WithTop O) < C.θ₂ :=
    C.lt_θ₂_of_le (Order.le_succ _) h
  have hlt2 : ((ω ^ η + 1 : O) : WithTop O) < C.θ₂ :=
    C.lt_θ₂_of_le (add_le_add_left le_add_self 1) h
  have hlt2' : ((ω ^ η : O) : WithTop O) < C.θ₂ :=
    C.lt_θ₂_of_le (Order.le_succ _) hlt2
  have hiso := C.first_recurrence_row2 (ζ := ζ) (η := η) hlt1
  have hmax1 : C.inJbar (ζ + ω ^ η) (C.ν (ζ + ω ^ η + 1)) :=
    (C.inJbar_of_succ_lt h).2 ⟨(C.ν_strictMono hlt1 h (Order.lt_succ _)).le, le_rfl⟩
  have hmax2 : C.inJbar (ω ^ η) (C.ν (ω ^ η + 1)) :=
    (C.inJbar_of_succ_lt hlt2).2 ⟨(C.ν_strictMono hlt2' hlt2 (Order.lt_succ _)).le, le_rfl⟩
  have hle1 : C.ν (ω ^ η) + (C.ν (ζ + ω ^ η + 1) - C.ν (ζ + ω ^ η)) ≤ C.ν (ω ^ η + 1) :=
    ((C.inJbar_of_succ_lt hlt2).1 (hiso.1.mapsTo hmax1)).2
  obtain ⟨x, hx_bar, hx_eq⟩ := hiso.1.surjOn hmax2
  have hx_le : x ≤ C.ν (ζ + ω ^ η + 1) := ((C.inJbar_of_succ_lt h).1 hx_bar).2
  have hle2 : C.ν (ω ^ η + 1) ≤ C.ν (ω ^ η) + (C.ν (ζ + ω ^ η + 1) - C.ν (ζ + ω ^ η)) := by
    rw [← hx_eq]
    exact add_le_add_right (sub_le_sub_right_ord hx_le) _
  have heq_add := le_antisymm hle1 hle2
  have hsub1 : C.ν (ω ^ η) + (C.ν (ω ^ η + 1) - C.ν (ω ^ η)) = C.ν (ω ^ η + 1) :=
    Ordinal.add_sub_cancel_of_le (C.ν_strictMono hlt2' hlt2 (Order.lt_succ _)).le
  exact add_left_cancel (heq_add.trans hsub1.symm)

/-- **Carlson (2016) Part II, Lemma 4.1**:
If `ω^η₂ < θ₂` and `η₁ < η₂`, then `J_{ω^η₁}` is `ρ`-isomorphic to a proper initial
segment `[ν_{ω^η₂}, ν_{ω^η₂} + d)` of `J_{ω^η₂}` (where `d = ν_{ω^η₁ + 1} - ν_{ω^η₁}`),
and `ν_{ω^η₂} + d ∈ J_{ω^η₂}`. -/
theorem lemma_4_1 {η₁ η₂ : O} (hη₂ : ((ω ^ η₂ : O) : WithTop O) < C.θ₂) (h12 : η₁ < η₂) :
    let d := C.ν (ω ^ η₁ + 1) - C.ν (ω ^ η₁)
    C.inJ (ω ^ η₂) (C.ν (ω ^ η₂) + d) ∧
    IsIso C.leR C.ρ {x | C.inJ (ω ^ η₁) x}
      {x | C.ν (ω ^ η₂) ≤ x ∧ x < C.ν (ω ^ η₂) + d}
      (fun x => C.ν (ω ^ η₂) + (x - C.ν (ω ^ η₁))) := by
  intro d
  have hη₂_pos : 0 < η₂ := (zero_le η₁).trans_lt h12
  have hω1_lt_ω2 : ω ^ η₁ < ω ^ η₂ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 h12
  have hω1_lt_θ₂ : ((ω ^ η₁ : O) : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hω1_lt_ω2.le hη₂
  have hω1_succ_lt_θ₂ : ((ω ^ η₁ + 1 : O) : WithTop O) < C.θ₂ :=
    C.succ_lt_θ₂_of_lt_opow hω1_lt_ω2 hη₂
  have hω2_lim : Order.IsSuccLimit (ω ^ η₂) := isSuccLimit_opow_omega hη₂_pos
  have hν1_le : C.ν (ω ^ η₁) ≤ C.ν (ω ^ η₁ + 1) :=
    (C.ν_strictMono hω1_lt_θ₂ hω1_succ_lt_θ₂ (Order.lt_succ _)).le
  have hν1_eq : C.ν (ω ^ η₁) + d = C.ν (ω ^ η₁ + 1) := Ordinal.add_sub_cancel_of_le hν1_le
  have hd_dvd : C.κ C.α ∣ d := by
    obtain ⟨q, hq⟩ := C.ν_succ_mul (ω ^ η₁) hω1_succ_lt_θ₂
    have : d = C.κ C.α * (q + 1) :=
      add_left_cancel (hν1_eq.trans hq)
    rw [this]; exact dvd_mul_right _ _
  have hJ1_eq : {x | C.inJ (ω ^ η₁) x} = {x | C.ν (ω ^ η₁) ≤ x ∧ x < C.ν (ω ^ η₁) + d} := by
    ext x; simp only [Set.mem_setOf_eq]; rw [C.inJ_of_succ_lt hω1_succ_lt_θ₂, hν1_eq]
  have h_inJ : C.inJ (ω ^ η₂) (C.ν (ω ^ η₂) + d) := by
    by_contra hnot
    -- First, if `ω^η₂ + 1 = θ₂`, derive a contradiction via `inJbar_of_leR1_top`
    have hcases : ((ω ^ η₂ + 1 : O) : WithTop O) = C.θ₂ ∨ ((ω ^ η₂ + 1 : O) : WithTop O) < C.θ₂ := by
      rcases C.θ₂_shape with htop | ⟨θ, hω, _, hθ⟩
      · right; rw [htop]; exact WithTop.coe_lt_top _
      · rw [hθ] at hη₂ ⊢
        have hlt_θ : ω ^ η₂ < θ + 1 := WithTop.coe_lt_coe.1 hη₂
        have hle_θ : ω ^ η₂ ≤ θ := Order.le_of_lt_succ hlt_θ
        rcases eq_or_lt_of_le hle_θ with heq | hlt
        · left; rw [heq]
        · right; exact WithTop.coe_lt_coe.2 (Order.succ_lt_succ hlt)
    rcases hcases with htop | hsucc_lt
    · -- Case 1: `ω^η₂ + 1 = θ₂`. Then `J_{ω^η₂}` is bounded (since `ν_{ω^η₂} + d ∉ J_{ω^η₂}`).
      have hnot_unb : ¬ ∀ x, C.ν (ω ^ η₂) ≤ x → C.inJ (ω ^ η₂) x :=
        fun hunb => hnot (hunb _ le_self_add)
      obtain ⟨m, hm_bar, hm_max⟩ := C.J_bounded_has_max hη₂ hnot_unb
      have hm_inJ : C.inJ (ω ^ η₂) m := (C.inJ_eq_bar_of_top htop).2 hm_bar
      have hm_lt : m < C.ν (ω ^ η₂) + d := by
        by_contra! hge
        exact hnot (C.inJ_down hm_inJ le_self_add hge)
      -- Show `leR 1 (ν (ω^η₂)) (m + 1)` via `leR1_iff_cover`
      have hν2_lt_m1 : C.ν (ω ^ η₂) < m + 1 :=
        (C.inJbar_ge hm_bar).trans_lt (Order.lt_succ m)
      have h1 : C.leR 1 (C.ν (ω ^ η₂)) (m + 1) := by
        rw [C.leR1_iff_cover hν2_lt_m1]
        intro X Y hXf hYf hXc hYc hXlt hYint
        -- Pick η < ω^η₂ with X < ν η
        obtain ⟨η, hη_lt, hX_lt_νη⟩ := C.finite_lt_ν_exists hη₂ hω2_lim hXf hXlt
        set ξ := η + ω ^ η₁
        have hξ_lt : ξ < ω ^ η₂ := (opow_omega_add_indecomp η₂).add_lt hη_lt hω1_lt_ω2
        have hξ_lt_θ₂ : (ξ : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hξ_lt.le hη₂
        have hξ_succ_lt : ((ξ + 1 : O) : WithTop O) < C.θ₂ :=
          C.succ_lt_θ₂_of_lt_opow hξ_lt hη₂
        have hξ_len : C.ν (ξ + 1) - C.ν ξ = d := C.inJ_shift_eq_of_first_rec hξ_succ_lt
        have hνξ_add : C.ν ξ + d = C.ν (ξ + 1) := by
          rw [← hξ_len, Ordinal.add_sub_cancel_of_le
            (C.ν_strictMono hξ_lt_θ₂ hξ_succ_lt (Order.lt_succ ξ)).le]
        -- Let `β = (m + 1) - ν (ω^η₂) ≤ d`
        set β := (m + 1) - C.ν (ω ^ η₂)
        have hβ_le_d : β ≤ d := by
          have : m + 1 ≤ C.ν (ω ^ η₂) + d := Order.succ_le_of_lt hm_lt
          exact sub_le_of_le_add_ord this
        have hν2_add_β : C.ν (ω ^ η₂) + β = m + 1 :=
          Ordinal.add_sub_cancel_of_le hν2_lt_m1.le
        have hiso := C.J_shift_iso (ξ₁ := ω ^ η₂) (ξ₂ := ξ) (β := β) hη₂ hξ_lt_θ₂ (by
          intro t ht
          have ht_le_m : C.ν (ω ^ η₂) + t ≤ m := by
            have hlt' : C.ν (ω ^ η₂) + t < m + 1 := by
              rw [← hν2_add_β]; exact add_lt_add_right ht _
            exact Order.le_of_lt_succ hlt'
          refine ⟨C.inJ_down hm_inJ le_self_add ht_le_m, ?_⟩
          rw [C.inJ_of_succ_lt hξ_succ_lt, ← hνξ_add]
          exact ⟨le_self_add, add_lt_add_right (ht.trans_le hβ_le_d) _⟩)
        set g : O → O := fun x => C.ν ξ + (x - C.ν (ω ^ η₂))
        have hY_sub : Y ⊆ {x | C.ν (ω ^ η₂) ≤ x ∧ x < C.ν (ω ^ η₂) + β} := by
          intro y hy; rw [hν2_add_β]; exact hYint y hy
        have hg_cov : IsCovering C.leR C.ρ (∅ ∪ Y) g := by
          rw [Set.empty_union]; exact hiso.2.1.mono hY_sub
        have hno2 : ∀ x ∈ X, (∃ y ∈ Y, C.leR 2 x y) → x ∈ (∅ : Set O) := by
          intro x hx ⟨y, hy, h2⟩
          have hy_bar : C.inJbar (ω ^ η₂) y :=
            C.inJbar_down hm_bar (hYint y hy).1 (Order.le_of_lt_succ (hYint y hy).2)
          exact False.elim (C.leR2_Jbar_lower_bound hη₂ hy_bar h2 (hXlt x hx))
        have hg_gt : ∀ x ∈ X, ∀ y ∈ Y, x < g y := by
          intro x hx y hy
          have hη_le_ξ : η ≤ ξ := le_self_add
          have hνη_le_νξ : C.ν η ≤ C.ν ξ := by
            rcases eq_or_lt_of_le hη_le_ξ with heq | hlt'
            · rw [heq]
            · exact (C.ν_strictMono (C.lt_θ₂_of_le hη_lt.le hη₂) hξ_lt_θ₂ hlt').le
          exact (hX_lt_νη x hx).trans_le (hνη_le_νξ.trans le_self_add)
        have hg_lt : ∀ y ∈ Y, g y < C.ν (ω ^ η₂) := by
          intro y hy
          have hmem := hiso.1.mapsTo (hY_sub hy)
          have h1' : g y < C.ν ξ + d := hmem.2.trans_le (add_le_add_right hβ_le_d _)
          rw [hνξ_add] at h1'
          have hξ1_le : ξ + 1 ≤ ω ^ η₂ := Order.succ_le_of_lt hξ_lt
          rcases eq_or_lt_of_le hξ1_le with heq | hlt'
          · exact heq ▸ h1'
          · exact h1'.trans (C.ν_strictMono hξ_succ_lt hη₂ hlt')
        obtain ⟨f, hf_cov, hf_fix, hf_Y⟩ :=
          C.cover_extend_R (a := 0) (Set.empty_subset _) hno2 hXlt hg_cov
            (fun _ h => False.elim h) hg_gt hg_lt
        exact ⟨f, hf_cov, hf_fix, fun y hy => hf_Y y hy ▸ hg_lt y hy⟩
      have hm1_bar : C.inJbar (ω ^ η₂) (m + 1) :=
        C.inJbar_of_leR1_top htop (C.inJbar_self hη₂) h1
      exact (Order.lt_succ m).not_ge (hm_max (m + 1) hm1_bar)
    · -- Case 2: `ω^η₂ + 1 < θ₂`. Then `J_{ω^η₂} = [ν_{ω^η₂}, ν_{ω^η₂ + 1})`.
      set d₂ := C.ν (ω ^ η₂ + 1) - C.ν (ω ^ η₂)
      have hν2_lt : C.ν (ω ^ η₂) < C.ν (ω ^ η₂ + 1) :=
        C.ν_strictMono hη₂ hsucc_lt (Order.lt_succ _)
      have hν2_eq : C.ν (ω ^ η₂) + d₂ = C.ν (ω ^ η₂ + 1) :=
        Ordinal.add_sub_cancel_of_le hν2_lt.le
      have hd₂_le_d : d₂ ≤ d := by
        by_contra! hgt
        apply hnot
        rw [C.inJ_of_succ_lt hsucc_lt, ← hν2_eq]
        exact ⟨le_self_add, add_lt_add_right hgt _⟩
      have hd₂_dvd : C.κ C.α ∣ d₂ := by
        obtain ⟨q, hq⟩ := C.ν_succ_mul (ω ^ η₂) hsucc_lt
        have : d₂ = C.κ C.α * (q + 1) :=
          add_left_cancel (hν2_eq.trans hq)
        rw [this]; exact dvd_mul_right _ _
      -- Show `leR2_down (ν (ω^η₂)) (ν (ω^η₂ + 1))`
      have hdown : C.leR2_down (C.ν (ω ^ η₂)) (C.ν (ω ^ η₂ + 1)) := by
        rw [C.leR2_down_iff hν2_lt]
        intro X Y hXf hYf hXc hYc hXlt hYint
        obtain ⟨η, hη_lt, hX_lt_νη⟩ := C.finite_lt_ν_exists hη₂ hω2_lim hXf hXlt
        set ξ := η + ω ^ η₁
        have hξ_lt : ξ < ω ^ η₂ := (opow_omega_add_indecomp η₂).add_lt hη_lt hω1_lt_ω2
        have hξ_lt_θ₂ : (ξ : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hξ_lt.le hη₂
        have hξ_succ_lt : ((ξ + 1 : O) : WithTop O) < C.θ₂ :=
          C.succ_lt_θ₂_of_lt_opow hξ_lt hη₂
        have hξ_len : C.ν (ξ + 1) - C.ν ξ = d := C.inJ_shift_eq_of_first_rec hξ_succ_lt
        have hνξ_add : C.ν ξ + d = C.ν (ξ + 1) := by
          rw [← hξ_len, Ordinal.add_sub_cancel_of_le
            (C.ν_strictMono hξ_lt_θ₂ hξ_succ_lt (Order.lt_succ ξ)).le]
        have hiso := C.J_shift_iso (ξ₁ := ω ^ η₂) (ξ₂ := ξ) (β := d₂) hη₂ hξ_lt_θ₂ (by
          intro t ht
          refine ⟨(C.inJ_of_succ_lt hsucc_lt).2 ⟨le_self_add, hν2_eq ▸ add_lt_add_right ht _⟩,
            (C.inJ_of_succ_lt hξ_succ_lt).2 ⟨le_self_add, hνξ_add ▸ add_lt_add_right (ht.trans_le hd₂_le_d) _⟩⟩)
        set s : O → O := fun x => C.ν ξ + (x - C.ν (ω ^ η₂))
        have hY_sub : Y ⊆ {x | C.ν (ω ^ η₂) ≤ x ∧ x < C.ν (ω ^ η₂) + d₂} := by
          intro y hy; rw [hν2_eq]; exact hYint y hy
        -- Helper: if `y ∈ Y` and `leR 1 y (ν (ω^η₂ + 1))`, then `leR 1 (s y) (ν ξ + d₂)`
        have hs_le1 : ∀ y ∈ Y, C.leR 1 y (C.ν (ω ^ η₂ + 1)) → C.leR 1 (s y) (C.ν ξ + d₂) := by
          intro y hy hy1
          have hd₂_lim : Order.IsSuccLimit (C.ν ξ + d₂) := by
            rcases hd₂_dvd with ⟨q, hq⟩
            have hq_pos : 0 < q := by
              rw [pos_iff_ne_zero]; intro h0
              rw [h0, mul_zero] at hq
              exact hν2_lt.ne (by rw [← hν2_eq, hq, add_zero])
            have hκα_lim : Order.IsSuccLimit (C.κ C.α) := isSuccLimit_of_addIndecomp C.κα_indecomp (by
              have : ω ≤ C.α := by
                have h1 : (1 : O) ≤ C.α := Order.one_le_iff_pos.2 C.α_pos
                calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
                  _ ≤ ω ^ C.α := Ordinal.opow_le_opow_right Ordinal.omega0_pos h1
                  _ = C.α := C.α_eps
              exact this.trans (C.κ_strictMono.id_le C.α))
            have hd₂_lim' : Order.IsSuccLimit d₂ := by
              rw [hq]; exact Ordinal.isSuccLimit_mul_left hκα_lim hq_pos
            exact isSuccLimit_add_left hd₂_lim'
          have hsy_lt : s y < C.ν ξ + d₂ := (hiso.1.mapsTo (hY_sub hy)).2
          apply C.leR_one_limit hd₂_lim hsy_lt
          intro z hsy_le hz_lt
          have hz_ge : C.ν ξ ≤ z := (hiso.1.mapsTo (hY_sub hy)).1.trans hsy_le
          obtain ⟨w, hw_mem, hw_eq⟩ := hiso.1.surjOn ⟨hz_ge, hz_lt⟩
          have hy_le_w : y ≤ w := by
            by_contra! hlt'
            have := hiso.2.1.1.1 hw_mem (hY_sub hy) hlt'
            exact hsy_le.not_gt (hw_eq ▸ this)
          have hy_le1_w : C.leR 1 y w :=
            C.leR_between_one hy_le_w (hν2_eq ▸ hw_mem.2).le hy1
          rw [← hw_eq]
          exact hiso.2.1.2 1 (Or.inl rfl) y (hY_sub hy) w hw_mem hy_le1_w
        have hno2 : ∀ x ∈ X, (∃ y ∈ Y, C.leR 2 x y) → x ∈ (∅ : Set O) := by
          intro x hx ⟨y, hy, h2⟩
          have hy_bar : C.inJbar (ω ^ η₂) y :=
            (C.inJbar_of_succ_lt hsucc_lt).2 ⟨(hYint y hy).1, (hYint y hy).2.le⟩
          exact False.elim (C.leR2_Jbar_lower_bound hη₂ hy_bar h2 (hXlt x hx))
        have hη_le_ξ : η ≤ ξ := le_self_add
        have hνη_le_νξ : C.ν η ≤ C.ν ξ := by
          rcases eq_or_lt_of_le hη_le_ξ with heq | hlt'
          · rw [heq]
          · exact (C.ν_strictMono (C.lt_θ₂_of_le hη_lt.le hη₂) hξ_lt_θ₂ hlt').le
        rcases eq_or_lt_of_le hd₂_le_d with heq | hd₂_lt
        · -- Subcase 2a: `d₂ = d`. Use `s` directly!
          have hs_cov : IsCovering C.leR C.ρ (∅ ∪ Y) s := by
            rw [Set.empty_union]; exact hiso.2.1.mono hY_sub
          have hs_gt : ∀ x ∈ X, ∀ y ∈ Y, x < s y := fun x hx y _ =>
            (hX_lt_νη x hx).trans_le (hνη_le_νξ.trans le_self_add)
          have hs_lt : ∀ y ∈ Y, s y < C.ν (ω ^ η₂) := by
            intro y hy
            have h1' : s y < C.ν (ξ + 1) := by
              rw [← hνξ_add, ← heq]; exact (hiso.1.mapsTo (hY_sub hy)).2
            have hξ1_le : ξ + 1 ≤ ω ^ η₂ := Order.succ_le_of_lt hξ_lt
            rcases eq_or_lt_of_le hξ1_le with heq' | hlt'
            · exact heq' ▸ h1'
            · exact h1'.trans (C.ν_strictMono hξ_succ_lt hη₂ hlt')
          obtain ⟨f, hf_cov, hf_fix, hf_Y⟩ :=
            C.cover_extend_R (a := 0) (Set.empty_subset _) hno2 hXlt hs_cov
              (fun _ h => False.elim h) hs_gt hs_lt
          refine ⟨f, hf_cov, hf_fix, fun y hy => hf_Y y hy ▸ hs_lt y hy, ?_⟩
          intro y hy hy1
          rw [hf_Y y hy]
          have h1' : C.leR 1 (s y) (C.ν (ξ + 1)) := by
            rw [← hνξ_add, ← heq]; exact hs_le1 y hy hy1
          exact C.leR_trans 1 (Or.inl rfl) h1' (C.ν_leR1_mono hη₂ (Order.succ_le_of_lt hξ_lt))
        · -- Subcase 2b: `d₂ < d`. Then `ν ξ + d₂ ∈ J_ξ` and `κ α ∣ ν ξ + d₂`, so `ν ξ ≤^ρ_2 ν ξ + d₂`!
          have h_inJξ : C.inJ ξ (C.ν ξ + d₂) := by
            rw [C.inJ_of_succ_lt hξ_succ_lt, ← hνξ_add]
            exact ⟨le_self_add, add_lt_add_right hd₂_lt _⟩
          have hdvd_sum : C.κ C.α ∣ C.ν ξ + d₂ := add_dvd_of_dvd (C.ν_dvd ξ hξ_lt_θ₂) hd₂_dvd
          have h2_ξ : C.leR 2 (C.ν ξ) (C.ν ξ + d₂) :=
            (C.ν_leR2_iff_dvd hξ_lt_θ₂ h_inJξ).2 hdvd_sum
          have hξ_lt_sum : C.ν ξ < C.ν ξ + d₂ := by
            have hd₂_pos : 0 < d₂ := by
              by_contra! h0
              have : d₂ = 0 := le_antisymm h0 (zero_le _)
              rw [this, add_zero] at hν2_eq; exact hν2_lt.ne hν2_eq
            simpa using add_lt_add_right hd₂_pos (C.ν ξ)
          have hdown_ξ : C.leR2_down (C.ν ξ) (C.ν ξ + d₂) :=
            ((C.leR2_iff_down_up hξ_lt_sum).1 h2_ξ).1
          -- `s[Y]` is finite and `ρ`-closed in `[ν ξ, ν ξ + d₂)`
          have hsY_fin : (s '' Y).Finite := hYf.image s
          have hsY_closed : IsClosed C.ρ (s '' Y) := by
            intro z hz
            rcases hz with ⟨y, hy, rfl⟩
            have hy_ge := (hYint y hy).1
            have hν2_dvd_ρ : C.ρ ∣ C.ν (ω ^ η₂) := dvd_trans C.ρ_dvd_κα (C.ν_dvd _ hη₂)
            have hνξ_dvd_ρ : C.ρ ∣ C.ν ξ := dvd_trans C.ρ_dvd_κα (C.ν_dvd _ hξ_lt_θ₂)
            have hq_mem : C.ρ * (y / C.ρ) ∈ Y := hYc y hy
            have hq_ge : C.ν (ω ^ η₂) ≤ C.ρ * (y / C.ρ) := by
              rcases hν2_dvd_ρ with ⟨q₀, hq₀⟩
              rw [hq₀]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq₀ ▸ hy_ge)) _
            have hsy_eq : C.ρ * (s y / C.ρ) = s (C.ρ * (y / C.ρ)) := by
              set r := y % C.ρ
              have hr : r < C.ρ := Ordinal.mod_lt y C.ρ_pos.ne'
              have hy_eq : C.ρ * (y / C.ρ) + r = y := Ordinal.div_add_mod y C.ρ
              have hsub_eq : y - C.ν (ω ^ η₂) = (C.ρ * (y / C.ρ) - C.ν (ω ^ η₂)) + r :=
                add_left_cancel (a := C.ν (ω ^ η₂)) (by
                  rw [Ordinal.add_sub_cancel_of_le hy_ge, ← add_assoc,
                    Ordinal.add_sub_cancel_of_le hq_ge, hy_eq])
              have hdvd_s : C.ρ ∣ s (C.ρ * (y / C.ρ)) :=
                add_dvd_of_dvd hνξ_dvd_ρ (sub_dvd_of_dvd hν2_dvd_ρ (dvd_mul_right _ _))
              rcases hdvd_s with ⟨q', hq'⟩
              have hsy_split : s y = C.ρ * q' + r := by
                show C.ν ξ + (y - C.ν (ω ^ η₂)) = C.ρ * q' + r
                rw [hsub_eq, ← add_assoc]; exact congrArg (· + r) hq'
              rw [hsy_split, mul_add_div_eq C.ρ_pos hr, ← hq']
            rw [hsy_eq]; exact ⟨C.ρ * (y / C.ρ), hq_mem, rfl⟩
          have hX_lt_νξ : ∀ x ∈ X, x < C.ν ξ := fun x hx =>
            (hX_lt_νη x hx).trans_le hνη_le_νξ
          have hsY_int : ∀ z ∈ s '' Y, C.ν ξ ≤ z ∧ z < C.ν ξ + d₂ := by
            rintro _ ⟨y, hy, rfl⟩; exact hiso.1.mapsTo (hY_sub hy)
          obtain ⟨g, hg_cov, hg_fix, hg_lt, hg_le1⟩ :=
            (C.leR2_down_iff hξ_lt_sum).1 hdown_ξ X (s '' Y) hXf hsY_fin hXc hsY_closed hX_lt_νξ hsY_int
          -- Define `h(x) = x` on `X` and `h(y) = g(s y)` on `Y`
          set h : O → O := fun y => g (s y)
          have hh_cov : IsCovering C.leR C.ρ (∅ ∪ Y) h := by
            rw [Set.empty_union]
            exact (hiso.2.1.mono hY_sub).comp (fun y hy => Or.inr ⟨y, hy, rfl⟩) hg_cov
          have hh_gt : ∀ x ∈ X, ∀ y ∈ Y, x < h y := by
            intro x hx y hy
            rw [← hg_fix x hx]
            exact hg_cov.1.1 (Or.inl hx) (Or.inr ⟨y, hy, rfl⟩)
              ((hX_lt_νξ x hx).trans_le (hsY_int _ ⟨y, hy, rfl⟩).1)
          have hνξ_lt_ν2 : C.ν ξ < C.ν (ω ^ η₂) := C.ν_strictMono hξ_lt_θ₂ hη₂ hξ_lt
          have hh_lt : ∀ y ∈ Y, h y < C.ν (ω ^ η₂) := fun y hy =>
            (hg_lt (s y) ⟨y, hy, rfl⟩).trans hνξ_lt_ν2
          obtain ⟨f, hf_cov, hf_fix, hf_Y⟩ :=
            C.cover_extend_R (a := 0) (Set.empty_subset _) hno2 hXlt hh_cov
              (fun _ h => False.elim h) hh_gt hh_lt
          refine ⟨f, hf_cov, hf_fix, fun y hy => hf_Y y hy ▸ hh_lt y hy, ?_⟩
          intro y hy hy1
          rw [hf_Y y hy]
          have h1' : C.leR 1 (g (s y)) (C.ν ξ) := hg_le1 (s y) ⟨y, hy, rfl⟩ (hs_le1 y hy hy1)
          exact C.leR_trans 1 (Or.inl rfl) h1' (C.ν_leR1_mono hη₂ hξ_lt.le)
      have h2_succ : C.leR 2 (C.ν (ω ^ η₂)) (C.ν (ω ^ η₂ + 1)) :=
        (C.leR2_iff_down_up hν2_lt).2 ⟨hdown, C.ν_leR2_up_succ hsucc_lt⟩
      exact C.ν_not_leR2_succ hsucc_lt h2_succ
  refine ⟨h_inJ, ?_⟩
  rw [hJ1_eq]
  exact C.J_shift_iso hω1_lt_θ₂ hη₂ (fun t ht =>
    ⟨(C.inJ_of_succ_lt hω1_succ_lt_θ₂).2 ⟨le_self_add, hν1_eq ▸ add_lt_add_right ht _⟩,
     C.inJ_down h_inJ le_self_add (add_le_add_right ht.le _)⟩)

/-- **Carlson (2016) Part II, Lemma 4.2**:
If `ω^η < θ₂` and `η' < η`, then `dom(ι_{ω^η'}) ⊆ dom(ι_{ω^η})`. -/
theorem lemma_4_2 {η' η : O} (hη : ((ω ^ η : O) : WithTop O) < C.θ₂) (hlt : η' < η) :
    ∀ σ, C.domIota (ω ^ η') σ → C.domIota (ω ^ η) σ := by
  have hω'_lt : ω ^ η' < ω ^ η := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hlt
  have hω'_lt_θ₂ : ((ω ^ η' : O) : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hω'_lt.le hη
  have hω'_succ_lt : ((ω ^ η' + 1 : O) : WithTop O) < C.θ₂ :=
    C.succ_lt_θ₂_of_lt_opow hω'_lt hη
  obtain ⟨q, hq⟩ := C.ν_succ_mul (ω ^ η') hω'_succ_lt
  set δ := q + 1
  have hν'_sub : C.ν (ω ^ η' + 1) - C.ν (ω ^ η') = C.κ C.α * δ :=
    add_left_cancel
      ((Ordinal.add_sub_cancel_of_le
        (C.ν_strictMono hω'_lt_θ₂ hω'_succ_lt (Order.lt_succ _)).le).trans hq)
  have h41 := (C.lemma_4_1 hη hlt).1
  rw [hν'_sub] at h41
  have hdom_max : C.domIota (ω ^ η) (C.α * δ) := by
    show C.inJbar (ω ^ η) (C.iota (ω ^ η) (C.α * δ))
    rw [C.iota_mul]
    exact C.inJ_to_bar h41
  intro σ hσ
  have hσ_le : σ ≤ C.α * δ := by
    have hbar : C.inJbar (ω ^ η') (C.iota (ω ^ η') σ) := hσ
    have hle_ν : C.iota (ω ^ η') σ ≤ C.ν (ω ^ η' + 1) :=
      ((C.inJbar_of_succ_lt hω'_succ_lt).1 hbar).2
    rw [hq, ← C.iota_mul (ω ^ η') δ] at hle_ν
    exact (C.iota_strictMono (ω ^ η')).le_iff_le.1 hle_ν
  exact C.domIota_down hdom_max hσ_le

/-- **Carlson (2016) Part II, Lemma 4.3**:
If `ξ < θ₂`, `ν_ξ <^ρ_2 ν'`, and `Y ⊆ [ν_ξ, ν')` is finite and `ρ`-closed with `ν_ξ ∈ Y`,
then there exist `η` with `ω^η < ξ` and a `ρ`-covering `h` of `Y` into `J_{ω^η}` such that
`h(ν_ξ) = ν_{ω^η}` and `h(μ) ≤^ρ_1 ν_{ω^η + 1}` whenever `μ ∈ Y` and `μ ≤^ρ_1 ν'`. -/
theorem lemma_4_3 {ξ ν' : O} (hξ : (ξ : WithTop O) < C.θ₂)
    (hlt : C.ν ξ < ν') (h2 : C.leR 2 (C.ν ξ) ν')
    {Y : Set O} (hYf : Y.Finite) (hYc : IsClosed C.ρ Y)
    (hYint : ∀ y ∈ Y, C.ν ξ ≤ y ∧ y < ν') (hνY : C.ν ξ ∈ Y) :
    ∃ η : O, ω ^ η < ξ ∧ ∃ h : O → O,
      IsCovering C.leR C.ρ Y h ∧
      (∀ y ∈ Y, C.inJ (ω ^ η) (h y)) ∧
      h (C.ν ξ) = C.ν (ω ^ η) ∧
      (∀ μ ∈ Y, C.leR 1 μ ν' → C.leR 1 (h μ) (C.ν (ω ^ η + 1))) := by
  have hξ_lim : Order.IsSuccLimit ξ := C.ν_leR2_isLimit hξ hlt h2
  have h1_lt_ξ : (1 : O) < ξ := by
    simpa [Order.succ_eq_add_one] using hξ_lim.succ_lt hξ_lim.pos
  have h1_lt_θ₂ : ((1 : O) : WithTop O) < C.θ₂ := C.lt_θ₂_of_le h1_lt_ξ.le hξ
  have h0_lt_θ₂ : ((0 : O) : WithTop O) < C.θ₂ := C.lt_θ₂_of_le (zero_le _) hξ
  have hν1_lt : C.ν 1 < C.ν ξ := C.ν_strictMono h1_lt_θ₂ hξ h1_lt_ξ
  -- Step 1: `h₁` from `leR2_down (ν ξ) ν'` fixing `X = {C.ν 1}`
  have hX1_closed : IsClosed C.ρ ({C.ν 1} : Set O) := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx
    have hdvd : C.ρ ∣ C.ν 1 := dvd_trans C.ρ_dvd_κα (C.ν_dvd 1 h1_lt_θ₂)
    rcases hdvd with ⟨q, hq⟩
    have : C.ρ * (C.ν 1 / C.ρ) = C.ν 1 := by
      rw [hq, show C.ρ * q = C.ρ * q + 0 from (add_zero _).symm, mul_add_div_eq C.ρ_pos C.ρ_pos, add_zero]
    rw [this]; exact Set.mem_singleton _
  have hdown := ((C.leR2_iff_down_up hlt).1 h2).1
  obtain ⟨h₁, hh₁_cov, hh₁_fix, hh₁_lt, hh₁_le1⟩ :=
    (C.leR2_down_iff hlt).1 hdown {C.ν 1} Y (Set.finite_singleton _) hYf hX1_closed hYc
      (fun x hx => by rw [Set.mem_singleton_iff] at hx; exact hx ▸ hν1_lt) hYint
  -- `ν 1 < h₁ y < ν ξ` for all `y ∈ Y`
  have hh₁_gt_ν1 : ∀ y ∈ Y, C.ν 1 < h₁ y := by
    intro y hy
    rw [← hh₁_fix (C.ν 1) (Set.mem_singleton _)]
    exact hh₁_cov.1.1 (Or.inl rfl) (Or.inr hy) (hν1_lt.trans_le (hYint y hy).1)
  have hν0_le_h1 : C.ν 0 ≤ h₁ (C.ν ξ) :=
    (C.ν_strictMono h0_lt_θ₂ h1_lt_θ₂ zero_lt_one).le.trans (hh₁_gt_ν1 _ hνY).le
  obtain ⟨ξ', hξ'_lt, hξ'_mem⟩ :=
    C.exists_J_of_lt_ν hξ hν0_le_h1 (hh₁_lt (C.ν ξ) hνY)
  have hξ'_lt_θ₂ : (ξ' : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hξ'_lt.le hξ
  have hξ'_succ_lt_ξ : ξ' + 1 < ξ := hξ_lim.succ_lt hξ'_lt
  have hξ'_succ_lt_θ₂ : ((ξ' + 1 : O) : WithTop O) < C.θ₂ :=
    C.lt_θ₂_of_le hξ'_succ_lt_ξ.le hξ
  have hξ'_pos : 0 < ξ' := by
    by_contra! h0
    have hξ'0 : ξ' = 0 := le_antisymm h0 (zero_le _)
    rw [hξ'0, C.inJ_of_succ_lt (by simpa [hξ'0] using hξ'_succ_lt_θ₂)] at hξ'_mem
    exact (hh₁_gt_ν1 _ hνY).not_ge (by simpa using hξ'_mem.2.le)
  -- `κ α ∣ h₁ (ν ξ)` and `ν ξ' ≤^ρ_2 h₁ (ν ξ)`
  have hh1ν_le1 : C.leR 1 (h₁ (C.ν ξ)) (C.ν ξ) :=
    hh₁_le1 (C.ν ξ) hνY (C.leR_two_to_one h2)
  have hh1ν_dvd : C.κ C.α ∣ h₁ (C.ν ξ) :=
    C.dvd_κα_of_leR1_mul (C.ν_dvd ξ hξ) (hh₁_lt (C.ν ξ) hνY) hh1ν_le1
  have hνξ'_leR2 : C.leR 2 (C.ν ξ') (h₁ (C.ν ξ)) :=
    (C.ν_leR2_iff_dvd hξ'_lt_θ₂ hξ'_mem).2 hh1ν_dvd
  -- Step 2: `h₂` on `R₁ := h₁ '' Y` shifting `[h₁(ν ξ), h₁(ν ξ) + ρ)` down to `[ν ξ', ν ξ' + ρ)`
  set b₀ := h₁ (C.ν ξ)
  set R₁ := h₁ '' Y
  have hR₁_ge : ∀ z ∈ R₁, b₀ ≤ z := by
    rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le (hYint y hy).1 with heq | hlt'
    · rw [← heq]
    · exact (hh₁_cov.1.1 (Or.inr hνY) (Or.inr hy) hlt').le
  have hR₁_lt : ∀ z ∈ R₁, z < C.ν ξ := by
    rintro _ ⟨y, hy, rfl⟩; exact hh₁_lt y hy
  have hR₁_fin : R₁.Finite := hYf.image h₁
  have hR₁_closed : IsClosed C.ρ R₁ := by
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    have hqY : C.ρ * (y / C.ρ) ∈ Y := hYc y hy
    have hr : y % C.ρ < C.ρ := Ordinal.mod_lt y C.ρ_pos.ne'
    have hy_eq : C.ρ * (y / C.ρ) + y % C.ρ = y := Ordinal.div_add_mod y C.ρ
    have hy_mem : C.ρ * (y / C.ρ) + y % C.ρ ∈ Y := by rwa [hy_eq]
    have hh1_eq : h₁ y = h₁ (C.ρ * (y / C.ρ)) + y % C.ρ := by
      rw [← hy_eq]
      exact hh₁_cov.1.2.2 (y / C.ρ) (y % C.ρ) hr (Or.inr hy_mem) (Or.inr hqY)
    have hdvd : C.ρ ∣ h₁ (C.ρ * (y / C.ρ)) :=
      hh₁_cov.1.2.1 _ (Or.inr hqY) (dvd_mul_right _ _)
    rcases hdvd with ⟨q', hq'⟩
    have hdiv : C.ρ * (h₁ y / C.ρ) = h₁ (C.ρ * (y / C.ρ)) := by
      rw [hh1_eq, hq', mul_add_div_eq C.ρ_pos hr]
    rw [hdiv]; exact ⟨C.ρ * (y / C.ρ), hqY, rfl⟩
  have hb₀_dvd_ρ : C.ρ ∣ b₀ := dvd_trans C.ρ_dvd_κα hh1ν_dvd
  have hνξ'_dvd_ρ : C.ρ ∣ C.ν ξ' := dvd_trans C.ρ_dvd_κα (C.ν_dvd ξ' hξ'_lt_θ₂)
  have hνξ'_le_b₀ : C.ν ξ' ≤ b₀ := C.inJbar_ge (C.inJ_to_bar hξ'_mem)
  have hρ_le_κα : C.ρ ≤ C.κ C.α :=
    (C.ρ_lt_α.le).trans (C.κ_strictMono.id_le C.α)
  classical
  set h₂ : O → O := fun z =>
    if C.ρ * (z / C.ρ) = b₀ then C.ν ξ' + z % C.ρ else z
  have hh₂_b₀ : h₂ b₀ = C.ν ξ' := by
    have hmod0 : b₀ % C.ρ = 0 := dvd_iff_mod_eq_zero.1 hb₀_dvd_ρ
    have hdiv : C.ρ * (b₀ / C.ρ) = b₀ := by
      have := Ordinal.div_add_mod b₀ C.ρ; rw [hmod0, add_zero] at this; exact this
    simp [h₂, hdiv, hmod0]
  have hh₂_other : ∀ z, b₀ + C.ρ ≤ z → h₂ z = z := by
    intro z hz
    have hne : C.ρ * (z / C.ρ) ≠ b₀ := by
      intro heq
      have hlt' : z < b₀ + C.ρ := by
        rw [← Ordinal.div_add_mod z C.ρ, heq]
        exact add_lt_add_right (Ordinal.mod_lt z C.ρ_pos.ne') _
      exact hz.not_gt hlt'
    simp [h₂, hne]
  have hh₂_cov : IsCovering C.leR C.ρ R₁ h₂ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · -- StrictMonoOn h₂ R₁
      intro x hx y hy hxy
      by_cases hx0 : C.ρ * (x / C.ρ) = b₀
      · by_cases hy0 : C.ρ * (y / C.ρ) = b₀
        · simp only [h₂, hx0, hy0, ↓reduceIte]
          have hx_eq : b₀ + x % C.ρ = x := by rw [← hx0]; exact Ordinal.div_add_mod x C.ρ
          have hy_eq : b₀ + y % C.ρ = y := by rw [← hy0]; exact Ordinal.div_add_mod y C.ρ
          have hmod_lt : x % C.ρ < y % C.ρ := by
            rw [← hx_eq, ← hy_eq] at hxy; exact (add_lt_add_iff_left b₀).1 hxy
          exact add_lt_add_right hmod_lt _
        · simp only [h₂, hx0, hy0, ↓reduceIte]
          have hy_ge : b₀ + C.ρ ≤ y := by
            by_contra! hlt'
            have hy_ge0 : b₀ ≤ y := hR₁_ge y hy
            have hq : C.ρ * (y / C.ρ) = b₀ := by
              rcases hb₀_dvd_ρ with ⟨q₀, hq₀⟩
              have hq_le : y / C.ρ ≤ q₀ := by
                have : y < C.ρ * (q₀ + 1) := by rw [mul_add_one, ← hq₀]; exact hlt'
                exact Order.le_of_lt_succ ((Ordinal.lt_mul_iff_div_lt C.ρ_pos.ne').1 this)
              have hq_ge : q₀ ≤ y / C.ρ := (Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq₀ ▸ hy_ge0)
              rw [le_antisymm hq_le hq_ge, ← hq₀]
            exact hy0 hq
          calc C.ν ξ' + x % C.ρ < C.ν ξ' + C.ρ := add_lt_add_right (Ordinal.mod_lt x C.ρ_pos.ne') _
            _ ≤ b₀ + C.ρ := add_le_add_left hνξ'_le_b₀ _
            _ ≤ y := hy_ge
      · have hy0 : C.ρ * (y / C.ρ) ≠ b₀ := by
          intro hy0
          have hx_ge : b₀ + C.ρ ≤ x := by
            by_contra! hlt'
            have hx_ge0 : b₀ ≤ x := hR₁_ge x hx
            have hq : C.ρ * (x / C.ρ) = b₀ := by
              rcases hb₀_dvd_ρ with ⟨q₀, hq₀⟩
              have hq_le : x / C.ρ ≤ q₀ := by
                have : x < C.ρ * (q₀ + 1) := by rw [mul_add_one, ← hq₀]; exact hlt'
                exact Order.le_of_lt_succ ((Ordinal.lt_mul_iff_div_lt C.ρ_pos.ne').1 this)
              have hq_ge : q₀ ≤ x / C.ρ := (Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq₀ ▸ hx_ge0)
              rw [le_antisymm hq_le hq_ge, ← hq₀]
            exact hx0 hq
          have hy_lt : y < b₀ + C.ρ := by
            rw [← Ordinal.div_add_mod y C.ρ, hy0]
            exact add_lt_add_right (Ordinal.mod_lt y C.ρ_pos.ne') _
          exact hxy.not_ge (hy_lt.le.trans hx_ge)
        simp only [h₂, hx0, hy0, ↓reduceIte]; exact hxy
    · -- preserves `ρ ∣ x`
      intro x _ hdvd
      by_cases hx0 : C.ρ * (x / C.ρ) = b₀
      · simp only [h₂, hx0, ↓reduceIte]
        rw [dvd_iff_mod_eq_zero.1 hdvd, add_zero]; exact hνξ'_dvd_ρ
      · simp only [h₂, hx0, ↓reduceIte]; exact hdvd
    · -- preserves `+ r` for `r < ρ`
      intro q r hr _ _
      have hdiv1 : (C.ρ * q + r) / C.ρ = q := mul_add_div_eq C.ρ_pos hr
      have hmod1 : (C.ρ * q + r) % C.ρ = r := mul_add_mod_eq C.ρ_pos hr
      have hdiv2 : (C.ρ * q) / C.ρ = q := by
        simpa using mul_add_div_eq C.ρ_pos C.ρ_pos (δ := q)
      have hmod2 : (C.ρ * q) % C.ρ = 0 := by
        simp [dvd_iff_mod_eq_zero.1 (dvd_mul_right C.ρ q)]
      by_cases hq : C.ρ * q = b₀
      · simp only [h₂, hdiv1, hmod1, hdiv2, hmod2, hq, ↓reduceIte, add_zero]
      · simp only [h₂, hdiv1, hdiv2, hq, ↓reduceIte]
    · -- preserves `leR k` for `k = 1, 2`
      intro k hk x hx y hy hxy
      rcases eq_or_lt_of_le (C.leR_le k hk hxy) with rfl | hlt_xy
      · exact C.leR_refl k hk _
      by_cases hx0 : C.ρ * (x / C.ρ) = b₀
      · have hx_eq : b₀ + x % C.ρ = x := by rw [← hx0]; exact Ordinal.div_add_mod x C.ρ
        by_cases hy0 : C.ρ * (y / C.ρ) = b₀
        · have hy_eq : b₀ + y % C.ρ = y := by rw [← hy0]; exact Ordinal.div_add_mod y C.ρ
          simp only [h₂, hx0, hy0, ↓reduceIte]
          by_cases hxmod : x % C.ρ = 0
          · rw [hxmod, add_zero]
            have hbx : x = b₀ := by rw [← hx_eq, hxmod, add_zero]
            have hymod_pos : 0 < y % C.ρ := by
              rw [pos_iff_ne_zero]; intro h0
              have : y = b₀ := by rw [← hy_eq, h0, add_zero]
              exact hlt_xy.ne (hbx.trans this.symm)
            have hymod_lt : y % C.ρ < C.κ C.α := (Ordinal.mod_lt y C.ρ_pos.ne').trans_le hρ_le_κα
            rcases hh1ν_dvd with ⟨d₀, hd₀⟩
            rcases C.ν_dvd ξ' hξ'_lt_θ₂ with ⟨d', hd'⟩
            rcases hk with rfl | rfl
            · have h1_trans : C.leR 1 (C.ν ξ') y :=
                C.leR_trans 1 (Or.inl rfl) (C.leR_two_to_one hνξ'_leR2) (hbx ▸ hxy)
              have hle_mid : C.ν ξ' + y % C.ρ ≤ y :=
                (add_le_add_left hνξ'_le_b₀ _).trans_eq hy_eq
              exact C.leR_between_one le_self_add hle_mid h1_trans
            · exfalso
              exact C.rtsi_no_leR2_into_small d₀ b₀ (y % C.ρ) hd₀.le hymod_pos hymod_lt
                (by rw [← hd₀, hy_eq]; exact hbx ▸ hxy)
          · -- `0 < x % ρ < y % ρ < ρ ≤ κ α`: use `rtsi_shift`!
            have hxm_pos : 0 < x % C.ρ := pos_iff_ne_zero.2 hxmod
            have hxm_le_ym : x % C.ρ ≤ y % C.ρ := by
              rw [← hx_eq, ← hy_eq] at hlt_xy; exact ((add_lt_add_iff_left b₀).1 hlt_xy).le
            have hym_lt : y % C.ρ < C.κ C.α := (Ordinal.mod_lt y C.ρ_pos.ne').trans_le hρ_le_κα
            rcases hh1ν_dvd with ⟨d₀, hd₀⟩
            rcases C.ν_dvd ξ' hξ'_lt_θ₂ with ⟨d', hd'⟩
            rw [hd']
            rw [C.rtsi_shift d' (x % C.ρ) (y % C.ρ) k hk hxm_pos hxm_le_ym hym_lt]
            rw [← C.rtsi_shift d₀ (x % C.ρ) (y % C.ρ) k hk hxm_pos hxm_le_ym hym_lt]
            rw [← hd₀, hx_eq, hy_eq]; exact hxy
        · -- `x ∈ [b₀, b₀ + ρ)` and `y ≥ b₀ + ρ`
          simp only [h₂, hx0, hy0, ↓reduceIte]
          by_cases hxmod : x % C.ρ = 0
          · rw [hxmod, add_zero]
            have hbx : x = b₀ := by rw [← hx_eq, hxmod, add_zero]
            have hν_to_b₀ : C.leR k (C.ν ξ') b₀ := by
              rcases hk with rfl | rfl
              · exact C.leR_two_to_one hνξ'_leR2
              · exact hνξ'_leR2
            exact C.leR_trans k hk hν_to_b₀ (hbx ▸ hxy)
          · exfalso
            have h1_xy : C.leR 1 x y := by
              rcases hk with rfl | rfl
              · exact hxy
              · exact C.leR_two_to_one hxy
            exact hxmod (dvd_iff_mod_eq_zero.1 (C.leR_div_left hlt_xy h1_xy))
      · have hy0 : C.ρ * (y / C.ρ) ≠ b₀ := by
          intro hy0
          have hx_ge : b₀ + C.ρ ≤ x := by
            by_contra! hlt'
            have hx_ge0 : b₀ ≤ x := hR₁_ge x hx
            have hq : C.ρ * (x / C.ρ) = b₀ := by
              rcases hb₀_dvd_ρ with ⟨q₀, hq₀⟩
              have hq_le : x / C.ρ ≤ q₀ := by
                have : x < C.ρ * (q₀ + 1) := by rw [mul_add_one, ← hq₀]; exact hlt'
                exact Order.le_of_lt_succ ((Ordinal.lt_mul_iff_div_lt C.ρ_pos.ne').1 this)
              have hq_ge : q₀ ≤ x / C.ρ := (Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq₀ ▸ hx_ge0)
              rw [le_antisymm hq_le hq_ge, ← hq₀]
            exact hx0 hq
          have hy_lt : y < b₀ + C.ρ := by
            rw [← Ordinal.div_add_mod y C.ρ, hy0]
            exact add_lt_add_right (Ordinal.mod_lt y C.ρ_pos.ne') _
          exact hlt_xy.not_ge (hy_lt.le.trans hx_ge)
        simp only [h₂, hx0, hy0, ↓reduceIte]; exact hxy
  -- Step 3: `h₃` covering `R₂ := h₂ '' R₁` into `ν (ξ' + 1)` fixing `X₂ := R₂ ∩ J_{ξ'}`
  set R₂ := h₂ '' R₁
  have hR₂_ge : ∀ z ∈ R₂, C.ν ξ' ≤ z := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw0 : C.ρ * (w / C.ρ) = b₀
    · simp only [h₂, hw0, ↓reduceIte]; exact le_self_add
    · simp only [h₂, hw0, ↓reduceIte]; exact hνξ'_le_b₀.trans (hR₁_ge w hw)
  have hR₂_lt : ∀ z ∈ R₂, z < C.ν ξ := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hw0 : C.ρ * (w / C.ρ) = b₀
    · simp only [h₂, hw0, ↓reduceIte]
      have hw_eq : b₀ + w % C.ρ = w := by rw [← hw0]; exact Ordinal.div_add_mod w C.ρ
      exact (add_le_add_left hνξ'_le_b₀ _).trans_lt (hw_eq.symm ▸ hR₁_lt w hw)
    · simp only [h₂, hw0, ↓reduceIte]; exact hR₁_lt w hw
  have hR₂_fin : R₂.Finite := hR₁_fin.image h₂
  have hR₂_closed : IsClosed C.ρ R₂ := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hqR₁ : C.ρ * (w / C.ρ) ∈ R₁ := hR₁_closed w hw
    have hr : w % C.ρ < C.ρ := Ordinal.mod_lt w C.ρ_pos.ne'
    have hw_eq : C.ρ * (w / C.ρ) + w % C.ρ = w := Ordinal.div_add_mod w C.ρ
    have hw_mem : C.ρ * (w / C.ρ) + w % C.ρ ∈ R₁ := by rwa [hw_eq]
    have hh2_eq : h₂ w = h₂ (C.ρ * (w / C.ρ)) + w % C.ρ := by
      rw [← hw_eq]
      exact hh₂_cov.1.2.2 (w / C.ρ) (w % C.ρ) hr hw_mem hqR₁
    have hdvd : C.ρ ∣ h₂ (C.ρ * (w / C.ρ)) :=
      hh₂_cov.1.2.1 _ hqR₁ (dvd_mul_right _ _)
    rcases hdvd with ⟨q', hq'⟩
    have hdiv : C.ρ * (h₂ w / C.ρ) = h₂ (C.ρ * (w / C.ρ)) := by
      rw [hh2_eq, hq', mul_add_div_eq C.ρ_pos hr]
    rw [hdiv]; exact ⟨C.ρ * (w / C.ρ), hqR₁, rfl⟩
  set X₂ : Set O := {z ∈ R₂ | z < C.ν (ξ' + 1)}
  set Y₂ : Set O := {z ∈ R₂ | C.ν (ξ' + 1) ≤ z}
  have hR₂_eq : R₂ = X₂ ∪ Y₂ := by
    ext z; constructor
    · intro hz
      rcases lt_or_ge z (C.ν (ξ' + 1)) with hlt' | hge'
      · exact Or.inl ⟨hz, hlt'⟩
      · exact Or.inr ⟨hz, hge'⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hX₂_closed : IsClosed C.ρ X₂ := by
    intro z ⟨hzR, hzlt⟩
    exact ⟨hR₂_closed z hzR, (Ordinal.mul_div_le z C.ρ).trans_lt hzlt⟩
  have hY₂_closed : IsClosed C.ρ Y₂ := by
    intro z ⟨hzR, hzge⟩
    refine ⟨hR₂_closed z hzR, ?_⟩
    have hdvd : C.ρ ∣ C.ν (ξ' + 1) := dvd_trans C.ρ_dvd_κα (C.ν_dvd _ hξ'_succ_lt_θ₂)
    rcases hdvd with ⟨q₀, hq₀⟩
    rw [hq₀]; exact mul_le_mul_right ((Ordinal.mul_le_iff_le_div C.ρ_pos.ne').1 (hq₀ ▸ hzge)) _
  have hν_succ_lt_νξ : C.ν (ξ' + 1) < C.ν ξ :=
    C.ν_strictMono hξ'_succ_lt_θ₂ hξ hξ'_succ_lt_ξ
  have h1_succ : C.leR 1 (C.ν (ξ' + 1)) (C.ν ξ) :=
    C.ν_leR1_mono hξ hξ'_succ_lt_ξ.le
  obtain ⟨h₃, hh₃_cov, hh₃_fix, hh₃_lt⟩ :=
    (C.leR1_iff_cover hν_succ_lt_νξ).1 h1_succ X₂ Y₂
      (hR₂_fin.subset (fun _ h => h.1)) (hR₂_fin.subset (fun _ h => h.1))
      hX₂_closed hY₂_closed (fun _ h => h.2) (fun z ⟨hzR, hzge⟩ => ⟨hzge, hR₂_lt z hzR⟩)
  have hνξ'_in_X₂ : C.ν ξ' ∈ X₂ :=
    ⟨⟨b₀, ⟨C.ν ξ, hνY, rfl⟩, hh₂_b₀⟩,
      C.ν_strictMono hξ'_lt_θ₂ hξ'_succ_lt_θ₂ (Order.lt_succ ξ')⟩
  have hh₃_in_J : ∀ z ∈ R₂, C.inJ ξ' (h₃ z) := by
    intro z hz
    rw [C.inJ_of_succ_lt hξ'_succ_lt_θ₂]
    refine ⟨?_, ?_⟩
    · have hz_ge : C.ν ξ' ≤ z := hR₂_ge z hz
      rcases eq_or_lt_of_le hz_ge with rfl | hlt'
      · rw [hh₃_fix _ hνξ'_in_X₂]
      · rw [← hh₃_fix _ hνξ'_in_X₂]
        exact (hh₃_cov.1.1 (Or.inl hνξ'_in_X₂) (hR₂_eq ▸ hz) hlt').le
    · rcases lt_or_ge z (C.ν (ξ' + 1)) with hlt' | hge'
      · rw [hh₃_fix z ⟨hz, hlt'⟩]; exact hlt'
      · exact hh₃_lt z ⟨hz, hge'⟩
  -- Step 4: Write `ξ' = ζ + ω^η` and use First Recurrence `h₄`
  obtain ⟨ζ, η, hξ'_eq, hωη_le⟩ := exists_add_opow_of_pos ξ' hξ'_pos
  have hωη_lt_ξ : ω ^ η < ξ := hωη_le.trans_lt hξ'_lt
  have hωη_lt_θ₂ : ((ω ^ η : O) : WithTop O) < C.θ₂ := C.lt_θ₂_of_le hωη_lt_ξ.le hξ
  have hωη_succ_lt_θ₂ : ((ω ^ η + 1 : O) : WithTop O) < C.θ₂ :=
    C.lt_θ₂_of_le (hξ_lim.succ_lt hωη_lt_ξ).le hξ
  have hiso4 := C.first_recurrence_row2 (ζ := ζ) (η := η) (hξ'_eq ▸ hξ'_lt_θ₂)
  set h₄ : O → O := fun z => C.ν (ω ^ η) + (z - C.ν ξ')
  have hh₄_eq : h₄ = fun z => C.ν (ω ^ η) + (z - C.ν (ζ + ω ^ η)) := by rw [← hξ'_eq]
  have hh₄_cov : IsCovering C.leR C.ρ {x | C.inJbar ξ' x} h₄ := by
    rw [hh₄_eq]; simpa [← hξ'_eq] using hiso4.2.1
  -- Compose `h = h₄ ∘ h₃ ∘ h₂ ∘ h₁`
  set h : O → O := h₄ ∘ h₃ ∘ h₂ ∘ h₁
  have hh₁_maps : Set.MapsTo h₁ Y R₁ := fun y hy => ⟨y, hy, rfl⟩
  have hh₂_maps : Set.MapsTo h₂ R₁ R₂ := fun z hz => ⟨z, hz, rfl⟩
  have hh₃_maps : Set.MapsTo h₃ R₂ {x | C.inJbar ξ' x} := fun z hz =>
    C.inJ_to_bar (hh₃_in_J z hz)
  have hh_cov : IsCovering C.leR C.ρ Y h := by
    have hc1 := hh₁_cov.mono (Set.subset_union_right : Y ⊆ {C.ν 1} ∪ Y)
    have hc12 := hc1.comp hh₁_maps hh₂_cov
    have hc123 := hc12.comp (fun y hy => hh₂_maps (hh₁_maps hy)) (hR₂_eq ▸ hh₃_cov)
    exact hc123.comp (fun y hy => hh₃_maps (hh₂_maps (hh₁_maps hy))) hh₄_cov
  have hlen_eq : C.ν (ξ' + 1) - C.ν ξ' = C.ν (ω ^ η + 1) - C.ν (ω ^ η) := by
    rw [hξ'_eq]; exact C.inJ_shift_eq_of_first_rec (hξ'_eq ▸ hξ'_succ_lt_θ₂)
  have hh₄_top : h₄ (C.ν (ξ' + 1)) = C.ν (ω ^ η + 1) := by
    show C.ν (ω ^ η) + (C.ν (ξ' + 1) - C.ν ξ') = C.ν (ω ^ η + 1)
    rw [hlen_eq]
    exact Ordinal.add_sub_cancel_of_le
      (C.ν_strictMono hωη_lt_θ₂ hωη_succ_lt_θ₂ (Order.lt_succ _)).le
  refine ⟨η, hωη_lt_ξ, h, hh_cov, ?_, ?_, ?_⟩
  · intro y hy
    have h3J : C.inJ ξ' (h₃ (h₂ (h₁ y))) := hh₃_in_J _ ⟨h₁ y, ⟨y, hy, rfl⟩, rfl⟩
    rw [C.inJ_of_succ_lt hξ'_succ_lt_θ₂] at h3J
    rw [C.inJ_of_succ_lt hωη_succ_lt_θ₂]
    refine ⟨le_self_add, ?_⟩
    rw [← hh₄_top]
    have hsub_lt : h₃ (h₂ (h₁ y)) - C.ν ξ' < C.ν (ξ' + 1) - C.ν ξ' := by
      have := h3J.2
      rw [← Ordinal.add_sub_cancel_of_le h3J.1,
        ← Ordinal.add_sub_cancel_of_le (C.ν_strictMono hξ'_lt_θ₂ hξ'_succ_lt_θ₂ (Order.lt_succ _)).le] at this
      exact (add_lt_add_iff_left (C.ν ξ')).1 this
    exact add_lt_add_right hsub_lt _
  · show h₄ (h₃ (h₂ b₀)) = C.ν (ω ^ η)
    rw [hh₂_b₀, hh₃_fix (C.ν ξ') hνξ'_in_X₂]
    simp [h₄]
  · intro μ hμ hμ1
    rcases eq_or_lt_of_le (hYint μ hμ).1 with rfl | hμ_gt
    · show C.leR 1 (h₄ (h₃ (h₂ b₀))) (C.ν (ω ^ η + 1))
      rw [hh₂_b₀, hh₃_fix (C.ν ξ') hνξ'_in_X₂]
      simpa [h₄] using C.ν_leR1_mono hωη_succ_lt_θ₂ (Order.le_succ (ω ^ η))
    · have hh1μ_le1 : C.leR 1 (h₁ μ) (C.ν ξ) := hh₁_le1 μ hμ hμ1
      have h2_μ : C.leR 2 (C.ν ξ) μ :=
        C.leR_between_two h2 (C.leR_between_one (hYint μ hμ).1 (hYint μ hμ).2.le (C.leR_two_to_one h2)) hμ1
      have hh1_2 : C.leR 2 b₀ (h₁ μ) :=
        hh₁_cov.2 2 (Or.inr rfl) (C.ν ξ) (Or.inr hνY) μ (Or.inr hμ) h2_μ
      have hh1μ_lt_succ : h₁ μ < C.ν (ξ' + 1) := by
        by_contra! hge
        obtain ⟨ζ', hζ'_lt, hζ'_mem⟩ :=
          C.exists_J_of_lt_ν hξ (hν0_le_h1.trans (C.leR_le 2 (Or.inr rfl) hh1_2)) (hh₁_lt μ hμ)
        have hξ'1_le_ζ' : ξ' + 1 ≤ ζ' := by
          by_contra! hlt'
          have hle' : ζ' ≤ ξ' := Order.le_of_lt_succ hlt'
          have hlt2 : h₁ μ < C.ν (ξ' + 1) := by
            have := ((C.inJ_of_succ_lt (C.lt_θ₂_of_le (Order.succ_le_of_lt hζ'_lt) hξ)).1 hζ'_mem).2
            rcases eq_or_lt_of_le hle' with rfl | hlt''
            · exact this
            · exact this.trans (C.ν_strictMono (C.lt_θ₂_of_le (Order.succ_le_of_lt hζ'_lt) hξ) hξ'_succ_lt_θ₂ (Order.succ_lt_succ hlt''))
          exact hge.not_gt hlt2
        have hb₀_lt_νζ' : b₀ < C.ν ζ' := by
          have hb₀_lt_succ : b₀ < C.ν (ξ' + 1) := ((C.inJ_of_succ_lt hξ'_succ_lt_θ₂).1 hξ'_mem).2
          rcases eq_or_lt_of_le hξ'1_le_ζ' with rfl | hlt'
          · exact hb₀_lt_succ
          · exact hb₀_lt_succ.trans (C.ν_strictMono hξ'_succ_lt_θ₂ (C.lt_θ₂_of_le hζ'_lt.le hξ) hlt')
        exact C.leR2_Jbar_lower_bound (C.lt_θ₂_of_le hζ'_lt.le hξ) (C.inJ_to_bar hζ'_mem) hh1_2 hb₀_lt_νζ'
      have hh1μ_dvd : C.κ C.α ∣ h₁ μ :=
        C.dvd_κα_of_leR1_mul (C.ν_dvd ξ hξ) (hh₁_lt μ hμ) hh1μ_le1
      have hb₀_lt_h1μ : b₀ < h₁ μ := hh₁_cov.1.1 (Or.inr hνY) (Or.inr hμ) hμ_gt
      have hh1μ_ge_b₀ρ : b₀ + C.ρ ≤ h₁ μ := by
        rcases hh1ν_dvd with ⟨d₀, hd₀⟩
        rcases hh1μ_dvd with ⟨d₁, hd₁⟩
        have hd_lt : d₀ < d₁ := by
          rw [hd₀, hd₁] at hb₀_lt_h1μ
          exact (mul_lt_mul_iff_right₀ C.κα_pos).1 hb₀_lt_h1μ
        have h1 : b₀ + C.κ C.α ≤ h₁ μ := by
          rw [hd₀, hd₁, ← mul_add_one]
          exact mul_le_mul_right (Order.succ_le_of_lt hd_lt) _
        exact (add_le_add_right hρ_le_κα b₀).trans h1
      have hh2_fix : h₂ (h₁ μ) = h₁ μ := hh₂_other (h₁ μ) hh1μ_ge_b₀ρ
      have hh1μ_in_X₂ : h₁ μ ∈ X₂ := ⟨⟨h₁ μ, ⟨μ, hμ, rfl⟩, hh2_fix⟩, hh1μ_lt_succ⟩
      have hh3_fix_μ : h₃ (h₂ (h₁ μ)) = h₁ μ := by rw [hh2_fix]; exact hh₃_fix (h₁ μ) hh1μ_in_X₂
      show C.leR 1 (h₄ (h₃ (h₂ (h₁ μ)))) (C.ν (ω ^ η + 1))
      rw [hh3_fix_μ, ← hh₄_top]
      have h1_mid : C.leR 1 (h₁ μ) (C.ν (ξ' + 1)) :=
        C.leR_between_one hh1μ_lt_succ.le hν_succ_lt_νξ.le hh1μ_le1
      have hmem1 : C.inJbar ξ' (h₁ μ) :=
        (C.inJbar_of_succ_lt hξ'_succ_lt_θ₂).2 ⟨hνξ'_le_b₀.trans hb₀_lt_h1μ.le, hh1μ_lt_succ.le⟩
      have hmem2 : C.inJbar ξ' (C.ν (ξ' + 1)) :=
        (C.inJbar_of_succ_lt hξ'_succ_lt_θ₂).2
          ⟨(C.ν_strictMono hξ'_lt_θ₂ hξ'_succ_lt_θ₂ (Order.lt_succ _)).le, le_rfl⟩
      exact hh₄_cov.2 1 (Or.inl rfl) (h₁ μ) hmem1 (C.ν (ξ' + 1)) hmem2 h1_mid

end CarlsonPart2Context

/-! ### 5. Axiom verification -/

#print axioms CarlsonPart2Context.lemma_3_2_part1
#print axioms CarlsonPart2Context.lemma_3_2_part2
#print axioms CarlsonPart2Context.lemma_3_2_part3
#print axioms CarlsonPart2Context.order_reduction_theorem
#print axioms CarlsonPart2Context.order_reduction_chain_length
#print axioms CarlsonPart2Context.lemma_4_1
#print axioms CarlsonPart2Context.lemma_4_2
#print axioms CarlsonPart2Context.lemma_4_3
