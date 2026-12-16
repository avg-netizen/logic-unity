import LogicUnity.CrossRepo.Wilken2021Subterm

/-!
# Wilken 2021, §2.2: fixed point level, Lemma 2.31, τ-localization (Definition 2.32, Lemma 2.33)

Clean-room, ordinal-only.  The syntactic objects of §2.2 are replaced by semantic ones:

* `lvl Ω m ξ = Ωₘ₊₁ · (ξ / Ωₘ₊₁)` is the fixed point level `Δ` of `ϑₘ(Δ + η)` (Convention 2.28).
  `lvl_split`: for `Ωₘ₊₁ ∣ Δ` and `η < Ωₘ₊₁` it returns `Δ`, and the remainder returns `η`.
* `lvl_lt_of_gt` — the comparison core of §2.2: if `ζ < ξ` but `ϑₘ(ξ) < ϑₘ(ζ)`, then
  `Δ(ζ) < Δ(ξ)`.
* `lemma_2_31` — **Lemma 2.31**: `ϑₘ(Γ+ρ) ∈ (α, α⁺)` forces `Γ < Δ` (for `α = ϑₘ(Δ+η)`,
  `α⁺ = ϑₘ(Δ+η+1)`).
* `IsTheta0 Ω α` — `α ∈ Tτ` is principal in `[τ, Ω₁)`, i.e. `α = ϑτ(ξ)` (Lemma 2.26).
  `arg0 Ω α` is its unique argument `ξ`.
* `locNext Ω α γ` — the element of `Pτ(α) \ (γ + 1)` with maximal argument (Def. 2.32).
  `loc Ω α : ℕ → Ordinal` is the localization sequence `α₀ = τ, α₁, …` (constant `α` once `α` is
  reached), and `locLen Ω α = n` is its length.
* `exists_loc_eq`, `loc_locLen`, `loc_lt_of_lt_locLen` — **Definition 2.32** is well defined: the
  sequence is strictly increasing and reaches `α` after finitely many steps.
* `arg_loc_lt'` — the arguments `ξ₁ > ξ₂ > ⋯ > ξₙ` strictly decrease.
* `loc_gap` — **Lemma 2.33(a)**.  `lvl_loc_lt` — **Lemma 2.33(b)**.  `loc_loc` — **Lemma 2.33(c)**.
* `loc_gap_lvl` — the reading of the guiding picture: no `ϑτ`-term strictly between `αᵢ` and
  `αᵢ₊₁` has a fixed point level above `Δᵢ₊₁`.
* `loc_lex`, `lemma_2_35` — **Lemma 2.35**: for `α < β` in `(τ, τ^∞) ∩ P` the τ-localization of
  `α` is lexicographically below that of `β` (`LocLexLT`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- The fixed point level `Δ` of an argument `ξ = Δ + η` of `ϑₘ` (Convention 2.28). -/
noncomputable def lvl (Ω : ℕ → Ordinal.{0}) (m : ℕ) (ξ : Ordinal.{0}) : Ordinal.{0} :=
  Ω (m + 1) * (ξ / Ω (m + 1))

theorem lvl_add_mod (m : ℕ) (ξ : Ordinal.{0}) : lvl Ω m ξ + ξ % Ω (m + 1) = ξ :=
  div_add_mod ξ _

theorem lvl_dvd (m : ℕ) (ξ : Ordinal.{0}) : Ω (m + 1) ∣ lvl Ω m ξ := dvd_mul_right _ _

theorem lvl_mono {m : ℕ} {ζ ξ : Ordinal.{0}} (h : ζ ≤ ξ) : lvl Ω m ζ ≤ lvl Ω m ξ :=
  mul_le_mul_right (div_le_left h _) _

section Level

variable (L : Ladder Ω)
include L

/-- Convention 2.28: the split `ξ = Δ + η` (`Ωₘ₊₁ ∣ Δ`, `η < Ωₘ₊₁`) is unique. -/
theorem lvl_split {m : ℕ} {Δ η : Ordinal.{0}} (hΔ : Ω (m + 1) ∣ Δ) (hη : η < Ω (m + 1)) :
    lvl Ω m (Δ + η) = Δ ∧ (Δ + η) % Ω (m + 1) = η := by
  obtain ⟨q, rfl⟩ := hΔ
  have h0 : Ω (m + 1) ≠ 0 := (L.pos _).ne'
  refine ⟨?_, ?_⟩
  · unfold lvl
    rw [mul_add_div q h0, div_eq_zero_of_lt hη, add_zero]
  · rw [mul_add_mod_self, mod_eq_of_lt hη]

theorem TLim_lvl {i m : ℕ} {ξ : Ordinal.{0}} (h : TLim Ω i ξ) : TLim Ω i (lvl Ω m ξ) :=
  TLim_of_summands_subset L h fun _ he => (summand_split L (m := m + 1)).1 he

theorem TLim_mod {i m : ℕ} {ξ : Ordinal.{0}} (h : TLim Ω i ξ) : TLim Ω i (ξ % Ω (m + 1)) :=
  TLim_of_summands_subset L h fun _ he => (summand_split L (m := m + 1)).2 he

/-- The core of §2.2: if `ζ < ξ` but `ϑₘ(ξ) < ϑₘ(ζ)`, the fixed point level strictly drops:
`Δ(ζ) < Δ(ξ)`. -/
theorem lvl_lt_of_gt {m : ℕ} {ζ ξ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω (m + 1))
    (hξ : ξ < thetaLimSup Ω (m + 1)) (hlt : ζ < ξ) (h : thetaLim Ω m ξ < thetaLim Ω m ζ) :
    lvl Ω m ζ < lvl Ω m ξ := by
  refine lt_of_le_of_ne (lvl_mono hlt.le) fun heq => ?_
  have hζT := ((lt_thetaLimSup_iff_TLim L).1 hζ).1
  have hξT := ((lt_thetaLimSup_iff_TLim L).1 hξ).1
  have h1 := thetaLim_le_starLim L hξ hζ hlt h
  have h2 := starLim_add_le L (TLim_lvl L (m := m) hζT) (TLim_mod L (m := m) hζT)
  rw [lvl_add_mod] at h2
  have h3 : starLim Ω m (lvl Ω m ζ) < thetaLim Ω m ξ := by
    rw [heq]
    exact (starLim_le_of_summands L hξT fun _ he => (summand_split L (m := m + 1)).1 he).trans_lt
      (starLim_lt_thetaLim L hξ)
  have hmodlt : ζ % Ω (m + 1) < ξ % Ω (m + 1) := by
    have e1 := lvl_add_mod (Ω := Ω) m ζ
    have e2 := lvl_add_mod (Ω := Ω) m ξ
    rw [heq] at e1
    have : lvl Ω m ξ + ζ % Ω (m + 1) < lvl Ω m ξ + ξ % Ω (m + 1) := by rw [e1, e2]; exact hlt
    exact (add_lt_add_iff_left _).1 this
  have h4 : starLim Ω m (ζ % Ω (m + 1)) < thetaLim Ω m ξ :=
    (starLim_le_self L (TLim_mod L hζT) (mod_lt _ (L.pos _).ne')).trans_lt
      (hmodlt.trans (mod_lt_thetaLim L hξ))
  exact absurd (h1.trans h2) (not_le.2 (max_lt h3 h4))

/-- **Lemma 2.31** (= 4.5 of [55]), argument form: for `α = ϑₘ(ξ)`, `α⁺ = ϑₘ(ξ + 1)` and
`ϑₘ(ζ) ∈ (α, α⁺)`, the fixed point level of `ζ` is strictly below that of `ξ`. -/
theorem lemma_2_31 {m : ℕ} {ξ ζ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (m + 1))
    (hζ : ζ < thetaLimSup Ω (m + 1)) (h1 : thetaLim Ω m ξ < thetaLim Ω m ζ)
    (h2 : thetaLim Ω m ζ < thetaLim Ω m (ξ + 1)) : lvl Ω m ζ < lvl Ω m ξ := by
  have hξT := (lt_thetaLimSup_iff_TLim L).1 hξ
  have h1T : TLim Ω (m + 1) 1 := TLim.lowΩ (L.one_lt m)
  have hξ1 : ξ + 1 < thetaLimSup Ω (m + 1) :=
    (lt_thetaLimSup_iff_TLim L).2 ⟨TLim.add hξT.1 h1T, L.add_one_lt hξT.2⟩
  rcases lt_trichotomy ζ ξ with hlt | rfl | hgt
  · exact lvl_lt_of_gt L hζ hξ hlt h1
  · exact absurd h1 (lt_irrefl _)
  · exfalso
    have hne : ζ ≠ ξ + 1 := fun e => by rw [e] at h2; exact lt_irrefl _ h2
    have hgt' : ξ + 1 < ζ := lt_of_le_of_ne (Order.add_one_le_of_lt hgt) hne.symm
    have h3 := thetaLim_le_starLim L hζ hξ1 hgt' h2
    have h4 := starLim_add_le L hξT.1 h1T
    have h5 : starLim Ω m 1 ≤ 1 := starLim_le_self L h1T (L.one_lt m)
    have h6 : starLim Ω m ξ < thetaLim Ω m ζ := (starLim_lt_thetaLim L hξ).trans h1
    have h7 : (1 : Ordinal.{0}) < thetaLim Ω m ζ :=
      ((Order.one_le_iff_pos.2 (L.pos m)).trans (Omega_le_thetaLim L m ξ)).trans_lt h1
    exact absurd (h3.trans h4) (not_le.2 (max_lt h6 (h5.trans_lt h7)))

/-- **Lemma 2.31** in Wilken's notation: for `α = ϑₘ(Δ + η)` and `ϑₘ(Γ + ρ) ∈ (α, α⁺)`
(`Ωₘ₊₁ ∣ Δ, Γ`; `η, ρ < Ωₘ₊₁`) we have `Γ < Δ`. -/
theorem lemma_2_31_split {m : ℕ} {Δ η Γ ρ : Ordinal.{0}} (hΔ : Ω (m + 1) ∣ Δ)
    (hη : η < Ω (m + 1)) (hΓ : Ω (m + 1) ∣ Γ) (hρ : ρ < Ω (m + 1))
    (hξ : Δ + η < thetaLimSup Ω (m + 1)) (hζ : Γ + ρ < thetaLimSup Ω (m + 1))
    (h1 : thetaLim Ω m (Δ + η) < thetaLim Ω m (Γ + ρ))
    (h2 : thetaLim Ω m (Γ + ρ) < thetaLim Ω m (Δ + η + 1)) : Γ < Δ := by
  have := lemma_2_31 L hξ hζ h1 h2
  rwa [(lvl_split L hΔ hη).1, (lvl_split L hΓ hρ).1] at this

end Level

/-! ### τ-localization (Definition 2.32) -/

/-- `α = ϑτ(ξ)` for some `ξ`: `α ∈ Tτ` is additively principal in `[τ, Ω₁)` (Lemma 2.26). -/
def IsTheta0 (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Prop :=
  TLim Ω 0 α ∧ IsPrincipal (· + ·) α ∧ Ω 0 ≤ α ∧ α < Ω 1

/-- The (unique, by Lemma 2.26) argument `ξ` of `α = ϑτ(ξ)`. -/
noncomputable def arg0 (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : Ordinal.{0} :=
  sInf {ξ | ξ < thetaLimSup Ω 1 ∧ thetaLim Ω 0 ξ = α}

/-- The candidates of Definition 2.32: `Pτ(α) \ (γ + 1)`. -/
def candSet (Ω : ℕ → Ordinal.{0}) (α γ : Ordinal.{0}) : Set Ordinal.{0} :=
  {β | β ∈ PSet Ω 0 0 α ∧ γ < β}

/-- Definition 2.32, one step: the element `ϑτ(ξ)` of `Pτ(α) \ (γ + 1)` with `ξ` maximal. -/
noncomputable def locNext (Ω : ℕ → Ordinal.{0}) (α γ : Ordinal.{0}) : Ordinal.{0} :=
  thetaLim Ω 0 (sSup (arg0 Ω '' candSet Ω α γ))

/-- **Definition 2.32**: the τ-localization `α₀ = τ < α₁ < ⋯ < αₙ = α`, continued constantly. -/
noncomputable def loc (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => Ω 0
  | i + 1 => if loc Ω α i < α then locNext Ω α (loc Ω α i) else loc Ω α i

/-- The length `n` of the τ-localization (`αₙ = α`). -/
noncomputable def locLen (Ω : ℕ → Ordinal.{0}) (α : Ordinal.{0}) : ℕ :=
  sInf {i | loc Ω α i = α}

theorem loc_zero (α : Ordinal.{0}) : loc Ω α 0 = Ω 0 := rfl

theorem loc_succ_of_lt {α : Ordinal.{0}} {i : ℕ} (h : loc Ω α i < α) :
    loc Ω α (i + 1) = locNext Ω α (loc Ω α i) := by
  rw [loc, if_pos h]

theorem loc_succ_of_not_lt {α : Ordinal.{0}} {i : ℕ} (h : ¬ loc Ω α i < α) :
    loc Ω α (i + 1) = loc Ω α i := by
  rw [loc, if_neg h]

section Localization

variable (L : Ladder Ω)
include L

theorem arg0_thetaLim {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω 1) :
    arg0 Ω (thetaLim Ω 0 ξ) = ξ := by
  have hne : ({ζ | ζ < thetaLimSup Ω 1 ∧ thetaLim Ω 0 ζ = thetaLim Ω 0 ξ}).Nonempty :=
    ⟨ξ, hξ, rfl⟩
  have hmem := csInf_mem hne
  exact (thetaLim_inj (j := 0) (k := 0) L hmem.1 hξ hmem.2).2

theorem IsTheta0.spec {α : Ordinal.{0}} (h : IsTheta0 Ω α) :
    arg0 Ω α < thetaLimSup Ω 1 ∧ TLim Ω 0 (arg0 Ω α) ∧ thetaLim Ω 0 (arg0 Ω α) = α := by
  obtain ⟨hT, hP, h1, h2⟩ := h
  obtain ⟨ξ, ⟨hd, hξ, he⟩, -⟩ := TLim_principal_unique (m := 0) L hT hP h1 h2
  rw [he, arg0_thetaLim L hd]
  exact ⟨hd, hξ, rfl⟩

theorem IsTheta0.of_PSet {α β : Ordinal.{0}} (hα : TLim Ω 0 α) (hβ : β ∈ PSet Ω 0 0 α) :
    IsTheta0 Ω β :=
  ⟨Sub.TLim_of L le_rfl hβ.1 hα, hβ.2⟩

/-- The elements of `Pτ(α)` are at most `α`: `α` is the largest `ϑτ`-subterm of itself. -/
theorem PSet_le_self {α β : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : β ∈ PSet Ω 0 0 α) : β ≤ α := by
  obtain ⟨hd, -, he⟩ := hα.spec L
  obtain ⟨hs, hP, h1, h2⟩ := hβ
  rw [← he] at hs ⊢
  rcases Sub.app_cases L hs hd with rfl | ⟨-, hs'⟩
  · exact le_rfl
  · exact (le_starLim_of_P L hs' hP h1 h2 ((lt_thetaLimSup_iff_TLim (k := 0) L).1 hd).1).trans
      (starLim_lt_thetaLim L hd).le

/-- `Pτ(α)` is closed under `γ = ϑτ(ξ) ↦ ξ*` (when `ξ* ≠ 0`). -/
theorem PSet_star_mem {α γ : Ordinal.{0}} (hα : TLim Ω 0 α) (hγ : γ ∈ PSet Ω 0 0 α) :
    starLim Ω 0 (arg0 Ω γ) = 0 ∨ starLim Ω 0 (arg0 Ω γ) ∈ PSet Ω 0 0 α := by
  obtain ⟨hd, -, he⟩ := (IsTheta0.of_PSet L hα hγ).spec L
  rcases starLim_mem L ((lt_thetaLimSup_iff_TLim (k := 0) L).1 hd).1 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨?_, h.2⟩
    have h' := Sub.app (k := 0) le_rfl hd (Sub.mono (Nat.zero_le 1) h.1)
    rw [he] at h'
    exact h'.trans hγ.1

/-- The descent argument behind Lemma 2.33 (a, c): if `S` consists of `ϑτ`-terms, is closed under
`ϑτ(ξ) ↦ ξ*`, and `γ ∈ S` lies above `ϑτ(ζ)` with every `γ' ∈ S ∩ [ϑτ(ζ), γ]` having argument
`≤ ζ`, then `ϑτ(ζ) ∈ S`. -/
theorem descent {S : Set Ordinal.{0}} (hS : ∀ γ ∈ S, IsTheta0 Ω γ)
    (hcl : ∀ γ ∈ S, starLim Ω 0 (arg0 Ω γ) = 0 ∨ starLim Ω 0 (arg0 Ω γ) ∈ S)
    {ζ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω 1) (γ : Ordinal.{0}) (hγ : γ ∈ S)
    (hle : thetaLim Ω 0 ζ ≤ γ)
    (harg : ∀ γ' ∈ S, thetaLim Ω 0 ζ ≤ γ' → γ' ≤ γ → arg0 Ω γ' ≤ ζ) : thetaLim Ω 0 ζ ∈ S := by
  refine WellFoundedLT.induction (motive := fun γ => γ ∈ S → thetaLim Ω 0 ζ ≤ γ →
    (∀ γ' ∈ S, thetaLim Ω 0 ζ ≤ γ' → γ' ≤ γ → arg0 Ω γ' ≤ ζ) → thetaLim Ω 0 ζ ∈ S)
    γ ?_ hγ hle harg
  intro γ IH hγ hle harg
  obtain ⟨hd, -, he⟩ := (hS γ hγ).spec L
  rcases hle.lt_or_eq with hlt | heq
  · have ha : arg0 Ω γ ≤ ζ := harg γ hγ hle le_rfl
    have ha' : arg0 Ω γ < ζ := lt_of_le_of_ne ha fun e => by
      rw [← e, he] at hlt; exact lt_irrefl _ hlt
    have h1 : thetaLim Ω 0 ζ ≤ starLim Ω 0 (arg0 Ω γ) :=
      thetaLim_le_starLim (m := 0) L hζ hd ha' (by rw [he]; exact hlt)
    rcases hcl γ hγ with h0 | hmem
    · exact absurd (h1.trans_eq h0) (not_le.2 (thetaLim_pos L 0 ζ))
    · have hlt' : starLim Ω 0 (arg0 Ω γ) < γ := by
        have := starLim_lt_thetaLim (m := 0) L hd
        rwa [he] at this
      exact IH _ hlt' hmem h1 fun γ' h1' h2' h3' => harg γ' h1' h2' (h3'.trans hlt'.le)
  · rw [heq]; exact hγ

omit L in
theorem IsTheta0.self_mem {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : α ∈ PSet Ω 0 0 α :=
  PSet_self hα.2.1 hα.2.2.1 hα.2.2.2

/-- Definition 2.32 is well defined at each step: `locNext Ω α γ` is the element of
`Pτ(α) \ (γ + 1)` with the largest argument. -/
theorem locNext_spec {α γ : Ordinal.{0}} (hα : IsTheta0 Ω α) (hγ : γ < α) :
    locNext Ω α γ ∈ PSet Ω 0 0 α ∧ γ < locNext Ω α γ ∧
      ∀ β ∈ PSet Ω 0 0 α, γ < β → arg0 Ω β ≤ arg0 Ω (locNext Ω α γ) := by
  have hfin : (arg0 Ω '' candSet Ω α γ).Finite :=
    ((PSet_finite L hα.1).subset fun _ hβ => hβ.1).image _
  have hne : (arg0 Ω '' candSet Ω α γ).Nonempty :=
    ⟨arg0 Ω α, α, ⟨hα.self_mem, hγ⟩, rfl⟩
  obtain ⟨β₀, ⟨hβ₀, hγβ₀⟩, hβe⟩ := hne.csSup_mem hfin
  have hspec := (IsTheta0.of_PSet L hα.1 hβ₀).spec L
  have hnext : locNext Ω α γ = β₀ := by
    unfold locNext
    rw [← hβe]
    exact hspec.2.2
  rw [hnext]
  refine ⟨hβ₀, hγβ₀, fun β hβ hγβ => ?_⟩
  rw [hβe]
  exact le_csSup hfin.bddAbove ⟨β, ⟨hβ, hγβ⟩, rfl⟩

theorem loc_mem {α : Ordinal.{0}} (hα : IsTheta0 Ω α) (i : ℕ) :
    loc Ω α i ≤ α ∧ (i = 0 ∨ loc Ω α i ∈ PSet Ω 0 0 α) := by
  induction i with
  | zero => exact ⟨by rw [loc_zero]; exact hα.2.2.1, Or.inl rfl⟩
  | succ i ih =>
    by_cases h : loc Ω α i < α
    · rw [loc_succ_of_lt h]
      have hs := locNext_spec L hα h
      exact ⟨PSet_le_self L hα hs.1, Or.inr hs.1⟩
    · rw [loc_succ_of_not_lt h]
      have he : loc Ω α i = α := le_antisymm ih.1 (not_lt.1 h)
      refine ⟨ih.1, Or.inr ?_⟩
      rw [he]
      exact hα.self_mem

/-- **Definition 2.32** terminates: the localization reaches `α` after finitely many steps. -/
theorem exists_loc_eq {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : ∃ i, loc Ω α i = α := by
  by_contra hcon
  have hlt : ∀ i, loc Ω α i < α := fun i =>
    lt_of_le_of_ne (loc_mem L hα i).1 fun e => hcon ⟨i, e⟩
  have hmono : StrictMono (loc Ω α) := strictMono_nat_of_lt_succ fun i => by
    rw [loc_succ_of_lt (hlt i)]
    exact (locNext_spec L hα (hlt i)).2.1
  have hfin : (Set.range (loc Ω α)).Finite := by
    refine ((Set.finite_singleton (Ω 0)).union (PSet_finite (j := 0) (m := 0) L hα.1)).subset ?_
    rintro _ ⟨i, rfl⟩
    rcases (loc_mem L hα i).2 with rfl | h
    · exact Or.inl (loc_zero α)
    · exact Or.inr h
  exact Set.infinite_range_of_injective hmono.injective hfin

theorem loc_locLen {α : Ordinal.{0}} (hα : IsTheta0 Ω α) : loc Ω α (locLen Ω α) = α :=
  Nat.sInf_mem (exists_loc_eq L hα)

theorem loc_lt_of_lt_locLen {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ}
    (hi : i < locLen Ω α) : loc Ω α i < α :=
  lt_of_le_of_ne (loc_mem L hα i).1 (Nat.notMem_of_lt_sInf hi)

theorem loc_mem_PSet {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : 1 ≤ i) :
    loc Ω α i ∈ PSet Ω 0 0 α :=
  ((loc_mem L hα i).2.resolve_left (by omega))

theorem loc_isTheta0 {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : 1 ≤ i) :
    IsTheta0 Ω (loc Ω α i) :=
  IsTheta0.of_PSet L hα.1 (loc_mem_PSet L hα hi)

/-- The localization is strictly increasing up to `αₙ = α`. -/
theorem loc_strictMono {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i j : ℕ} (hij : i < j)
    (hj : j ≤ locLen Ω α) : loc Ω α i < loc Ω α j := by
  induction j, hij using Nat.le_induction with
  | base =>
    have h := loc_lt_of_lt_locLen L hα (by omega : i < locLen Ω α)
    rw [loc_succ_of_lt h]
    exact (locNext_spec L hα h).2.1
  | succ k hk ih =>
    have h := loc_lt_of_lt_locLen L hα (by omega : k < locLen Ω α)
    rw [loc_succ_of_lt h]
    exact (ih (by omega)).trans (locNext_spec L hα h).2.1

theorem eq_of_arg0_eq {β γ : Ordinal.{0}} (hβ : IsTheta0 Ω β) (hγ : IsTheta0 Ω γ)
    (h : arg0 Ω β = arg0 Ω γ) : β = γ := by
  rw [← (hβ.spec L).2.2, ← (hγ.spec L).2.2, h]

/-- Consecutive arguments strictly decrease: `ξᵢ₊₂ < ξᵢ₊₁`. -/
theorem arg_loc_lt {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {j : ℕ} (hj : j + 1 < locLen Ω α) :
    arg0 Ω (loc Ω α (j + 1 + 1)) < arg0 Ω (loc Ω α (j + 1)) := by
  have hj0 : loc Ω α j < α := loc_lt_of_lt_locLen L hα (by omega)
  have hj1 : loc Ω α (j + 1) < α := loc_lt_of_lt_locLen L hα hj
  have e1 : loc Ω α (j + 1) = locNext Ω α (loc Ω α j) := loc_succ_of_lt hj0
  have e2 : loc Ω α (j + 1 + 1) = locNext Ω α (loc Ω α (j + 1)) := loc_succ_of_lt hj1
  have s1 := locNext_spec L hα hj0
  have s2 := locNext_spec L hα hj1
  have hle : arg0 Ω (loc Ω α (j + 1 + 1)) ≤ arg0 Ω (loc Ω α (j + 1)) := by
    rw [e1]
    refine s1.2.2 _ ?_ ?_
    · rw [e2]; exact s2.1
    · rw [e2]; exact (s1.2.1.trans_eq e1.symm).trans s2.2.1
  refine lt_of_le_of_ne hle fun e => ?_
  have := eq_of_arg0_eq L (loc_isTheta0 L hα (by omega)) (loc_isTheta0 L hα (by omega)) e
  exact absurd this (ne_of_gt (by rw [e2]; exact s2.2.1))

/-- The arguments `ξ₁ > ξ₂ > ⋯ > ξₙ` of the localization strictly decrease. -/
theorem arg_loc_lt' {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i k : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk : k ≤ locLen Ω α) : arg0 Ω (loc Ω α k) < arg0 Ω (loc Ω α i) := by
  induction k, hik using Nat.le_induction with
  | base =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact arg_loc_lt L hα (by omega)
  | succ k hk' ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (arg_loc_lt L hα (by omega)).trans (ih (by omega))

/-- **Lemma 2.33(a)**: for `i < n` and `β = ϑτ(ζ) ∈ (αᵢ, αᵢ₊₁)` we have `ζ < ξᵢ₊₁`,
the argument of `αᵢ₊₁`. -/
theorem loc_gap {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : i < locLen Ω α)
    {ζ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω 1) (h1 : loc Ω α i < thetaLim Ω 0 ζ)
    (h2 : thetaLim Ω 0 ζ < loc Ω α (i + 1)) : ζ < arg0 Ω (loc Ω α (i + 1)) := by
  have hi' := loc_lt_of_lt_locLen L hα hi
  have e := loc_succ_of_lt hi'
  have s := locNext_spec L hα hi'
  rw [e] at h2 ⊢
  by_contra hcon
  have hge : arg0 Ω (locNext Ω α (loc Ω α i)) ≤ ζ := not_lt.1 hcon
  have hmem : thetaLim Ω 0 ζ ∈ PSet Ω 0 0 α :=
    descent L (fun γ hγ => IsTheta0.of_PSet L hα.1 hγ) (fun γ hγ => PSet_star_mem L hα.1 hγ) hζ
      _ s.1 h2.le (fun γ' hγ' hle _ => (s.2.2 γ' hγ' (h1.trans_le hle)).trans hge)
  have h3 := s.2.2 _ hmem h1
  rw [arg0_thetaLim L hζ] at h3
  have h4 : ζ = arg0 Ω (locNext Ω α (loc Ω α i)) := le_antisymm h3 hge
  have h5 : thetaLim Ω 0 ζ = locNext Ω α (loc Ω α i) := by
    rw [h4]; exact ((IsTheta0.of_PSet L hα.1 s.1).spec L).2.2
  rw [h5] at h2
  exact lt_irrefl _ h2

/-- Lemma 2.33(a), level form: a `ϑτ`-term strictly between `αᵢ` and `αᵢ₊₁` has fixed point level
at most `Δᵢ₊₁`. -/
theorem loc_gap_lvl {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : i < locLen Ω α)
    {ζ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω 1) (h1 : loc Ω α i < thetaLim Ω 0 ζ)
    (h2 : thetaLim Ω 0 ζ < loc Ω α (i + 1)) : lvl Ω 0 ζ ≤ lvl Ω 0 (arg0 Ω (loc Ω α (i + 1))) :=
  lvl_mono (loc_gap L hα hi hζ h1 h2).le

/-- **Lemma 2.33(b)**: the fixed point levels `Δ₁ > Δ₂ > ⋯ > Δₙ` strictly decrease (each is a
multiple of `Ω₁` by `lvl_dvd`). -/
theorem lvl_loc_lt {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : 1 ≤ i)
    (hin : i < locLen Ω α) :
    lvl Ω 0 (arg0 Ω (loc Ω α (i + 1))) < lvl Ω 0 (arg0 Ω (loc Ω α i)) := by
  have hA := (loc_isTheta0 L hα hi).spec L
  have hB := (loc_isTheta0 L hα (by omega : 1 ≤ i + 1)).spec L
  refine lvl_lt_of_gt (m := 0) L hB.1 hA.1 (arg_loc_lt' L hα hi (Nat.lt_succ_self i) hin) ?_
  rw [hA.2.2, hB.2.2]
  exact loc_strictMono L hα (Nat.lt_succ_self i) hin

theorem lvl_loc_lt' {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i k : ℕ} (hi : 1 ≤ i) (hik : i < k)
    (hk : k ≤ locLen Ω α) :
    lvl Ω 0 (arg0 Ω (loc Ω α k)) < lvl Ω 0 (arg0 Ω (loc Ω α i)) := by
  induction k, hik using Nat.le_induction with
  | base => exact lvl_loc_lt L hα hi hk
  | succ k hk' ih => exact (lvl_loc_lt L hα (by omega) hk).trans (ih (by omega))

/-- The step of Lemma 2.33(c): for `j < i ≤ n`, the localization step of `αᵢ` at `αⱼ` is `αⱼ₊₁`. -/
theorem locNext_loc {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i j : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ locLen Ω α) (hji : j < i) :
    locNext Ω (loc Ω α i) (loc Ω α j) = loc Ω α (j + 1) := by
  have hβ := loc_isTheta0 L hα hi1
  have hβα := loc_mem_PSet L hα hi1
  have hjα : loc Ω α j < α := loc_lt_of_lt_locLen L hα (by omega)
  have hjβ : loc Ω α j < loc Ω α i := loc_strictMono L hα hji hi
  have e := loc_succ_of_lt hjα
  have sα := locNext_spec L hα hjα
  have sβ := locNext_spec L hβ hjβ
  have hsub : ∀ γ ∈ PSet Ω 0 0 (loc Ω α i), γ ∈ PSet Ω 0 0 α := fun γ hγ =>
    ⟨hγ.1.trans hβα.1, hγ.2⟩
  have hnext_mem : loc Ω α (j + 1) ∈ PSet Ω 0 0 (loc Ω α i) := by
    have hspec := (loc_isTheta0 L hα (by omega : 1 ≤ j + 1)).spec L
    rw [← hspec.2.2]
    refine descent L (fun γ hγ => IsTheta0.of_PSet L hβ.1 hγ)
      (fun γ hγ => PSet_star_mem L hβ.1 hγ) hspec.1 _ (hβ.self_mem) ?_ ?_
    · rw [hspec.2.2]
      rcases (show j + 1 ≤ i by omega).lt_or_eq with h | h
      · exact (loc_strictMono L hα h hi).le
      · rw [h]
    · intro γ' hγ' hle _
      rw [hspec.2.2] at hle
      rw [e] at hle ⊢
      exact sα.2.2 γ' (hsub γ' hγ') ((sα.2.1).trans_le hle)
  have h1 : arg0 Ω (loc Ω α (j + 1)) ≤ arg0 Ω (locNext Ω (loc Ω α i) (loc Ω α j)) :=
    sβ.2.2 _ hnext_mem (by rw [e]; exact sα.2.1)
  have h2 : arg0 Ω (locNext Ω (loc Ω α i) (loc Ω α j)) ≤ arg0 Ω (loc Ω α (j + 1)) := by
    rw [e]; exact sα.2.2 _ (hsub _ sβ.1) sβ.2.1
  exact eq_of_arg0_eq L (IsTheta0.of_PSet L hβ.1 sβ.1)
    (loc_isTheta0 L hα (by omega)) (le_antisymm h2 h1)

/-- **Lemma 2.33(c)**: for `i ≤ n`, `(α₀, …, αᵢ)` is the τ-localization of `αᵢ`. -/
theorem loc_loc {α : Ordinal.{0}} (hα : IsTheta0 Ω α) {i : ℕ} (hi : i ≤ locLen Ω α) :
    locLen Ω (loc Ω α i) = i ∧ ∀ j ≤ i, loc Ω (loc Ω α i) j = loc Ω α j := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · refine ⟨Nat.eq_zero_of_le_zero (Nat.sInf_le (show loc Ω (loc Ω α 0) 0 = loc Ω α 0 from rfl)),
      fun j hj => ?_⟩
    rw [Nat.eq_zero_of_le_zero hj]; rfl
  have hβ := loc_isTheta0 L hα hi1
  have hagree : ∀ j ≤ i, loc Ω (loc Ω α i) j = loc Ω α j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' := ih (by omega)
      have hlt : loc Ω (loc Ω α i) j < loc Ω α i := by
        rw [hj']; exact loc_strictMono L hα (by omega) hi
      rw [loc_succ_of_lt hlt, hj']
      exact locNext_loc L hα hi1 hi (by omega)
  refine ⟨le_antisymm (Nat.sInf_le (show loc Ω (loc Ω α i) i = loc Ω α i from hagree i le_rfl)) ?_,
    hagree⟩
  by_contra hcon
  have hlt : locLen Ω (loc Ω α i) < i := not_le.1 hcon
  have h1 := loc_locLen L hβ
  rw [hagree _ hlt.le] at h1
  exact absurd h1 (loc_strictMono L hα hlt hi).ne

/-! ### Lemma 2.35: localizations compare lexicographically -/

/-- `(τ, τ^∞) ∩ P` consists of `ϑτ`-terms (via `Tτ ∩ Ω₁ = τ^∞`, Convention 2.20). -/
theorem isTheta0_of_lt_oneInf {α : Ordinal.{0}} (hP : IsPrincipal (· + ·) α) (h1 : Ω 0 ≤ α)
    (h2 : α < oneInf Ω) : IsTheta0 Ω α :=
  ⟨(TLim_zero_iff_lt_oneInf L (h2.trans (oneInf_lt L))).2 h2, hP, h1, h2.trans (oneInf_lt L)⟩

/-- A `ϑτ`-term `δ` with `βₖ < δ ≤ β` (`k ≥ 1`) has argument below that of `βₖ`. -/
theorem arg_lt_of_between {β δ : Ordinal.{0}} (hβ : IsTheta0 Ω β) {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ locLen Ω β) (hδ : IsTheta0 Ω δ) (h1 : loc Ω β k < δ) (h2 : δ ≤ β) :
    arg0 Ω δ < arg0 Ω (loc Ω β k) := by
  have hd := hδ.spec L
  have key : ∀ j, k ≤ j → j ≤ locLen Ω β → δ ≤ loc Ω β j →
      arg0 Ω δ < arg0 Ω (loc Ω β k) := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro _ h; exact absurd h (not_le.2 h1)
    | succ j hkj ih =>
      intro hj h
      by_cases hle : δ ≤ loc Ω β j
      · exact ih (by omega) hle
      · have hlt : loc Ω β j < δ := not_le.1 hle
        have hdec := arg_loc_lt' L hβ hk (by omega : k < j + 1) hj
        rcases h.lt_or_eq with h' | h'
        · have g := loc_gap L hβ (by omega : j < locLen Ω β) hd.1 (by rw [hd.2.2]; exact hlt)
            (by rw [hd.2.2]; exact h')
          exact g.trans hdec
        · rw [h']; exact hdec
  exact key _ hkm le_rfl (by rw [loc_locLen L hβ]; exact h2)

/-- The strict lexicographic order on τ-localizations `(α₁, …, αₙ) <lex (β₁, …, βₘ)`
(with the common entry `α₀ = β₀ = τ` included, which changes nothing). -/
def LocLexLT (Ω : ℕ → Ordinal.{0}) (α β : Ordinal.{0}) : Prop :=
  (locLen Ω α < locLen Ω β ∧ ∀ i ≤ locLen Ω α, loc Ω α i = loc Ω β i) ∨
    ∃ k, 1 ≤ k ∧ k ≤ locLen Ω α ∧ k ≤ locLen Ω β ∧ (∀ i < k, loc Ω α i = loc Ω β i) ∧
      loc Ω α k < loc Ω β k

/-- **Lemma 2.35** (= 5.2 of [16]), for `ϑτ`-terms: `α < β` implies that the τ-localization of
`α` is lexicographically below that of `β`. -/
theorem loc_lex {α β : Ordinal.{0}} (hα : IsTheta0 Ω α) (hβ : IsTheta0 Ω β) (hαβ : α < β) :
    LocLexLT Ω α β := by
  classical
  have hex : ∃ k, ¬ (k ≤ locLen Ω α ∧ k ≤ locLen Ω β ∧ loc Ω α k = loc Ω β k) :=
    ⟨locLen Ω α + 1, fun h => by omega⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, ¬ (k ≤ locLen Ω α ∧ k ≤ locLen Ω β ∧ loc Ω α k = loc Ω β k) ∧
      ∀ i < k, i ≤ locLen Ω α ∧ i ≤ locLen Ω β ∧ loc Ω α i = loc Ω β i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    exact hk ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  have hprev := hmin (k - 1) (by omega)
  by_cases hkn : k ≤ locLen Ω α
  · by_cases hkm : k ≤ locLen Ω β
    · have hne : loc Ω α k ≠ loc Ω β k := fun e => hk ⟨hkn, hkm, e⟩
      refine Or.inr ⟨k, hk1, hkn, hkm, fun i hi => (hmin i hi).2.2, ?_⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exfalso
        have e1 : k - 1 + 1 = k := by omega
        have hd := (loc_isTheta0 L hβ hk1).spec L
        have hlow : loc Ω α (k - 1) < loc Ω β k := by
          rw [hprev.2.2]; exact loc_strictMono L hβ (by omega) hkm
        have h' : loc Ω β k < loc Ω α (k - 1 + 1) := by rw [e1]; exact h
        have g := loc_gap L hα (by omega : k - 1 < locLen Ω α) hd.1 (by rw [hd.2.2]; exact hlow)
          (by rw [hd.2.2]; exact h')
        rw [e1] at g
        have g2 := arg_lt_of_between L hβ hk1 hkm (loc_isTheta0 L hα hk1) h
          ((loc_mem L hα k).1.trans hαβ.le)
        exact lt_asymm g g2
    · exfalso
      have hm' : k - 1 = locLen Ω β := by omega
      have e := hprev.2.2
      rw [hm', loc_locLen L hβ] at e
      have h := loc_strictMono L hα (show locLen Ω β < locLen Ω α by omega) le_rfl
      rw [e, loc_locLen L hα] at h
      exact lt_asymm hαβ h
  · have hn' : k - 1 = locLen Ω α := by omega
    have e := hprev.2.2
    refine Or.inl ⟨?_, fun i hi => (hmin i (by omega)).2.2⟩
    rcases lt_trichotomy (locLen Ω α) (locLen Ω β) with h | h | h
    · exact h
    · exfalso
      rw [hn', loc_locLen L hα, h, loc_locLen L hβ] at e
      exact hαβ.ne e
    · exfalso
      have := hprev.2.1
      omega

/-- **Lemma 2.35** in Wilken's hypotheses: `α, β ∈ (τ, τ^∞) ∩ P`, `α < β`. -/
theorem lemma_2_35 {α β : Ordinal.{0}} (hαP : IsPrincipal (· + ·) α) (hβP : IsPrincipal (· + ·) β)
    (hα : Ω 0 < α) (hβ : β < oneInf Ω) (hαβ : α < β) : LocLexLT Ω α β :=
  loc_lex L (isTheta0_of_lt_oneInf L hαP hα.le (hαβ.trans hβ))
    (isTheta0_of_lt_oneInf L hβP (hα.trans hαβ).le hβ) hαβ

end Localization

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_add_mod
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_dvd
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_mono
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_split
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_lvl
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_mod
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_lt_of_gt
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_31
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_31_split
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_zero
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_succ_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_succ_of_not_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.arg0_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.IsTheta0.spec
#print axioms LogicUnity.CrossRepo.Wilken2021.IsTheta0.of_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.PSet_le_self
#print axioms LogicUnity.CrossRepo.Wilken2021.PSet_star_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.descent
#print axioms LogicUnity.CrossRepo.Wilken2021.IsTheta0.self_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.locNext_spec
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.exists_loc_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_locLen
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_lt_of_lt_locLen
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_mem_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_isTheta0
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.eq_of_arg0_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.arg_loc_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.arg_loc_lt'
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_gap
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_gap_lvl
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_loc_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.lvl_loc_lt'
#print axioms LogicUnity.CrossRepo.Wilken2021.locNext_loc
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_loc
#print axioms LogicUnity.CrossRepo.Wilken2021.isTheta0_of_lt_oneInf
#print axioms LogicUnity.CrossRepo.Wilken2021.arg_lt_of_between
#print axioms LogicUnity.CrossRepo.Wilken2021.loc_lex
#print axioms LogicUnity.CrossRepo.Wilken2021.lemma_2_35
