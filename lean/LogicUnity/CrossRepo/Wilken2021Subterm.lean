import LogicUnity.CrossRepo.Wilken2021LimCompare
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Wilken 2021, Definition 2.23 and Remark 2.25: subterms, `Pₘ(α)` and `α*ₘ`, semantically

Clean-room, ordinal-only.  Wilken's `Subτⱼ(α)` is defined by recursion on the unique term of `α`.
Here it is an inductive relation on ordinals, `Sub Ω j β α` ("`β` is a subterm of `α`, with
`ϑₖ`-values for `k < j` atomic").  It decomposes `α` along its additive normal form (`summand`)
and along `α = ϑₖ(ζ)` with `k ≥ j` and `ζ` in the domain of `ϑₖ` (`app`).  The decomposition is
unique by Lemma 2.26 (`Sub.app_cases`, `Sub.add_cases`), so no term syntax is needed.

* `PSet Ω j m α = Subⱼ(α) ∩ P ∩ [Ωₘ, Ωₘ₊₁)`.  Wilken's `Pₘ(α)` is `PSet Ω m m α`.
* `PSet_finite` — `Pₘ(α)` is finite for `α ∈ Tτ`.
* `mem_K_iff` — **the parameter hull is read off the subterms**: for `ξ ∈ Tⁿₘ₊₁` and
  `δ ≤ Ωₘ₊₁`, `ξ ∈ Cⁿₘ(0, δ)` iff every element of `Subₘ₊₁(ξ) ∩ P ∩ [Ωₘ, Ωₘ₊₁)` is `< δ`.
* `starLim_isGreatest` — **Remark 2.25.3**: `α*ₘ = max(Subₘ₊₁(α) ∩ P ∩ [Ωₘ,Ωₘ₊₁) ∪ {0})`.
* `starLim_isGreatest_P` — **Definition 2.23**: `α*ₘ = max(Pₘ(α) ∪ {0})`.  This identifies the
  semantic `star` of W2 with Wilken's syntactic `α*ₘ`, which W2 left as a reading claim.
* Toolkit for §2.2: `starLim_add_le`, `starLim_le_self`, `starLim_thetaLim`,
  `starLim_le_of_summands`, and the normal-form split `ξ = Δ + η` with `Ωₘ₊₁ ∣ Δ`, `η < Ωₘ₊₁`
  (`summand_of_summand_mod`, `summand_of_summand_div`, `mod_lt_thetaLim`).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

variable {Ω : ℕ → Ordinal.{0}}

/-- **Definition 2.23** (semantic): `Sub Ω j β α` iff `β ∈ Subτⱼ(α)`. -/
inductive Sub (Ω : ℕ → Ordinal.{0}) (j : ℕ) (β : Ordinal.{0}) : Ordinal.{0} → Prop
  | refl : Sub Ω j β β
  | summand {α e : Ordinal.{0}} : Summand e α → ω ^ e < α → Sub Ω j β (ω ^ e) → Sub Ω j β α
  | app {k : ℕ} {ζ : Ordinal.{0}} : j ≤ k → ζ < thetaLimSup Ω (k + 1) → Sub Ω j β ζ →
      Sub Ω j β (thetaLim Ω k ζ)

/-- `Subⱼ(α) ∩ P ∩ [Ωₘ, Ωₘ₊₁)`; Wilken's `Pₘ(α)` is `PSet Ω m m α`. -/
def PSet (Ω : ℕ → Ordinal.{0}) (j m : ℕ) (α : Ordinal.{0}) : Set Ordinal.{0} :=
  {β | Sub Ω j β α ∧ IsPrincipal (· + ·) β ∧ Ω m ≤ β ∧ β < Ω (m + 1)}

theorem mem_PSet {j m : ℕ} {α β : Ordinal.{0}} :
    β ∈ PSet Ω j m α ↔ Sub Ω j β α ∧ IsPrincipal (· + ·) β ∧ Ω m ≤ β ∧ β < Ω (m + 1) :=
  Iff.rfl

theorem PSet_self {j m : ℕ} {x : Ordinal.{0}} (hP : IsPrincipal (· + ·) x) (h1 : Ω m ≤ x)
    (h2 : x < Ω (m + 1)) : x ∈ PSet Ω j m x :=
  mem_PSet.2 ⟨Sub.refl, hP, h1, h2⟩

namespace Sub

variable {j : ℕ} {α β γ : Ordinal.{0}}

theorem trans (h₁ : Sub Ω j β γ) (h₂ : Sub Ω j γ α) : Sub Ω j β α := by
  induction h₂ with
  | refl => exact h₁
  | summand he hlt _ ih => exact summand he hlt ih
  | app hk hζ _ ih => exact app hk hζ ih

theorem mono {j' : ℕ} (hjj : j ≤ j') (h : Sub Ω j' β α) : Sub Ω j β α := by
  induction h with
  | refl => exact refl
  | summand he hlt _ ih => exact summand he hlt ih
  | app hk hζ _ ih => exact app (hjj.trans hk) hζ ih

theorem of_summand {e : Ordinal.{0}} (he : Summand e α) (h : Sub Ω j β (ω ^ e)) :
    Sub Ω j β α := by
  rcases (summand_le he).lt_or_eq with hlt | heq
  · exact summand he hlt h
  · rwa [← heq]

section WithLadder

variable (L : Ladder Ω)
include L

/-- Below `Ωⱼ` nothing is a `ϑₖ`-value with `k ≥ j`: subterms are normal-form pieces. -/
theorem le_of_lt_Omega (h : Sub Ω j β α) (hα : α < Ω j) : β ≤ α := by
  induction h with
  | refl => exact le_rfl
  | summand _ hlt _ ih => exact (ih (hlt.trans hα)).trans hlt.le
  | @app k ζ hk _ _ _ =>
    exact absurd hα (not_lt.2 ((L.strictMono.monotone hk).trans (Omega_le_thetaLim L k ζ)))

theorem add_cases {a b : Ordinal.{0}} (h : Sub Ω j β (a + b)) :
    β = a + b ∨ Sub Ω j β a ∨ Sub Ω j β b := by
  generalize hx : a + b = x at h
  cases h with
  | refl => exact Or.inl rfl
  | summand he _ hs =>
    rw [← hx] at he
    rcases summand_add he with h' | h'
    · exact Or.inr (Or.inl (of_summand h' hs))
    · exact Or.inr (Or.inr (of_summand h' hs))
  | @app k ζ hk hζ hs =>
    have hP : IsPrincipal (· + ·) (a + b) := by rw [hx]; exact thetaLim_principal L k ζ
    have h' : Sub Ω j β (a + b) := by rw [hx]; exact app hk hζ hs
    rcases principal_add_cases hP with e | e
    · rw [e] at h'; exact Or.inr (Or.inl h')
    · rw [e] at h'; exact Or.inr (Or.inr h')

/-- Unique decomposition of a `ϑₖ`-value: its proper subterms are those of the argument. -/
theorem app_cases {k : ℕ} {ζ : Ordinal.{0}} (h : Sub Ω j β (thetaLim Ω k ζ))
    (hζ : ζ < thetaLimSup Ω (k + 1)) : β = thetaLim Ω k ζ ∨ (j ≤ k ∧ Sub Ω j β ζ) := by
  generalize hx : thetaLim Ω k ζ = x at h
  cases h with
  | refl => exact Or.inl rfl
  | summand he hlt _ =>
    rw [← hx] at he hlt
    rw [summand_principal (thetaLim_principal L k ζ) he] at hlt
    exact absurd hlt (lt_irrefl _)
  | @app k' ζ' hk' hζ' hs =>
    obtain ⟨rfl, rfl⟩ := thetaLim_inj L hζ hζ' hx
    exact Or.inr ⟨hk', hs⟩

/-- Subterms of elements of `Tᵢ` are in `Tᵢ` (for `i ≤ j`). -/
theorem TLim_of {i : ℕ} (hij : i ≤ j) (h : Sub Ω j β α) (hα : TLim Ω i α) : TLim Ω i β := by
  induction h with
  | refl => exact hα
  | summand he _ _ ih => exact ih (TLim_summand L hα _ he)
  | app hk hζ _ ih => exact ih (TLim_theta_inv L hα (hij.trans hk) hζ)

/-- If every normal-form summand of `a` is one of `ξ`, nonzero principal subterms of `a` are
subterms of `ξ`. -/
theorem of_summands_subset {a ξ : Ordinal.{0}} (hS : ∀ e, Summand e a → Summand e ξ)
    (h : Sub Ω j β a) (hβ : IsPrincipal (· + ·) β) (hβ0 : β ≠ 0) : Sub Ω j β ξ := by
  by_cases ha : IsPrincipal (· + ·) a ∧ a ≠ 0
  · obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 ha.1).resolve_left ha.2
    have he' : ω ^ e = a := he
    refine of_summand (hS e (by rw [← he']; exact summand_opow_self e)) ?_
    rw [he']; exact h
  · cases h with
    | refl => exact absurd ⟨hβ, hβ0⟩ ha
    | summand he _ hs => exact of_summand (hS _ he) hs
    | @app k ζ _ _ _ => exact absurd ⟨thetaLim_principal L k ζ, (thetaLim_pos L k ζ).ne'⟩ ha

end WithLadder

end Sub

section Finite

variable (L : Ladder Ω)
include L

/-- An element of `Tτ` has only finitely many subterms `≥ τ`. -/
theorem sub_finite {j : ℕ} {α : Ordinal.{0}} (hα : TLim Ω 0 α) :
    {β | Sub Ω j β α ∧ Ω 0 ≤ β}.Finite := by
  induction hα with
  | @lowΩ x hx =>
    refine Set.finite_empty.subset fun β hβ => ?_
    obtain ⟨hs, hβ⟩ := hβ
    exact absurd ((Sub.le_of_lt_Omega L hs
      (hx.trans_le (L.strictMono.monotone (Nat.zero_le j)))).trans_lt hx) (not_lt.2 hβ)
  | @add a b _ _ iha ihb =>
    refine ((Set.finite_singleton (a + b)).union (iha.union ihb)).subset fun β hβ => ?_
    obtain ⟨hs, hβ⟩ := hβ
    rcases Sub.add_cases L hs with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hβ⟩)
    · exact Or.inr (Or.inr ⟨h, hβ⟩)
  | @high k ζ hk hζ hT ih =>
    refine ((Set.finite_singleton (thetaLim Ω k ζ)).union ih).subset fun β hβ => ?_
    obtain ⟨hs, hβ⟩ := hβ
    rcases Sub.app_cases L hs (TLim_dom L hT hk hζ) with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, hβ⟩

/-- `Pₘ(α)` (indeed every `Subⱼ(α) ∩ P ∩ [Ωₘ, Ωₘ₊₁)`) is finite for `α ∈ Tτ`. -/
theorem PSet_finite {j m : ℕ} {α : Ordinal.{0}} (hα : TLim Ω 0 α) : (PSet Ω j m α).Finite :=
  (sub_finite L hα).subset fun _ hβ =>
    ⟨hβ.1, (L.strictMono.monotone (Nat.zero_le m)).trans hβ.2.2.1⟩

end Finite

/-! ### The parameter hull `Cⁿₘ(0, δ)` is read off the subterms -/

section Kchar

variable (L : Ladder Ω) {n m : ℕ}
include L

theorem K_PSet_lt {δ x : Ordinal.{0}} (hδ : δ ≤ Ω (m + 1)) (h : C Ω n m 0 δ x) :
    ∀ β ∈ PSet Ω (m + 1) m x, β < δ := by
  induction h with
  | lowΩ hx =>
    intro β hβ
    obtain ⟨hs, -, h1, -⟩ := hβ
    exact absurd ((Sub.le_of_lt_Omega L hs (hx.trans (L.lt_succ m))).trans_lt hx) (not_lt.2 h1)
  | lowβ hx =>
    intro β hβ
    exact (Sub.le_of_lt_Omega L hβ.1 (hx.trans_le hδ)).trans_lt hx
  | @add a b _ _ ih₁ ih₂ =>
    intro β hβ
    obtain ⟨hs, hP, h1, h2⟩ := hβ
    rcases Sub.add_cases L hs with rfl | hs | hs
    · rcases principal_add_cases hP with e | e
      · rw [e] at hP h1 h2 ⊢; exact ih₁ _ (PSet_self hP h1 h2)
      · rw [e] at hP h1 h2 ⊢; exact ih₂ _ (PSet_self hP h1 h2)
    · exact ih₁ β ⟨hs, hP, h1, h2⟩
    · exact ih₂ β ⟨hs, hP, h1, h2⟩
  | @high k ζ hk hkn hζ hmem ih =>
    intro β hβ
    obtain ⟨hs, hP, h1, h2⟩ := hβ
    have hd : ζ < dom Ω n k := lt_dom L hk.le hkn hδ hmem hζ
    rw [← thetaLim_eq_of_lt_dom L hkn hd] at hs
    rcases Sub.app_cases L hs (hd.trans_le (dom_le_thetaLimSup L n k)) with rfl | ⟨-, hs'⟩
    · exact absurd h2 (not_lt.2 ((L.strictMono.monotone (Nat.succ_le_of_lt hk)).trans
        (Omega_le_thetaLim L k ζ)))
    · exact ih β ⟨hs', hP, h1, h2⟩
  | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)

theorem K_of_PSet {δ ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ)
    (hδ : ∀ β ∈ PSet Ω (m + 1) m ξ, β < δ) : C Ω n m 0 δ ξ := by
  have claim : ∀ e, Summand e ξ → (∀ β ∈ PSet Ω (m + 1) m (ω ^ e), β < δ) →
      C Ω n m 0 δ (ω ^ e) := by
    clear hδ
    unfold Tp at hξ
    induction hξ with
    | lowΩ hx => exact fun e he _ => Hull.lowΩ ((summand_le he).trans_lt hx)
    | lowβ hx =>
      intro e he hP
      rcases lt_or_ge (ω ^ e) (Ω m) with h | h
      · exact Hull.lowΩ h
      · exact Hull.lowβ
          (hP _ (PSet_self (isPrincipal_add_omega0_opow e) h ((summand_le he).trans_lt hx)))
    | add _ _ ih₁ ih₂ => exact fun e he => (summand_add he).elim (ih₁ e) (ih₂ e)
    | @high k ζ hk hkn hζ hmem ih =>
      intro e he hP
      rw [summand_principal (theta_principal hkn L) he] at hP ⊢
      have hd : ζ < dom Ω n k := lt_dom L hk.le hkn le_rfl hmem hζ
      have he' := thetaLim_eq_of_lt_dom L hkn hd
      refine Hull.high hk hkn hζ (mem_of_summands L fun e' he'' => ih e' he'' fun β hβ => hP β ?_)
      obtain ⟨hs, h1⟩ := hβ
      refine mem_PSet.2 ⟨?_, h1⟩
      rw [← he']
      exact Sub.app (Nat.succ_le_of_lt hk) (hd.trans_le (dom_le_thetaLimSup L n k))
        (Sub.of_summand he'' hs)
    | self hξ _ _ => exact absurd hξ (not_lt_zero0 _)
  exact mem_of_summands L fun e he => claim e he fun β hβ =>
    hδ β (mem_PSet.2 ⟨Sub.of_summand he hβ.1, hβ.2⟩)

/-- For `ξ ∈ Tⁿₘ₊₁` and `δ ≤ Ωₘ₊₁`: `ξ ∈ Cⁿₘ(0, δ)` iff all of `Subₘ₊₁(ξ) ∩ P ∩ [Ωₘ, Ωₘ₊₁)`
lies below `δ`. -/
theorem mem_K_iff {δ ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) (hδ : δ ≤ Ω (m + 1)) :
    C Ω n m 0 δ ξ ↔ ∀ β ∈ PSet Ω (m + 1) m ξ, β < δ :=
  ⟨K_PSet_lt L hδ, K_of_PSet L hξ⟩

theorem le_star_of_PSet {ξ β : Ordinal.{0}} (hξ : Tp Ω n m ξ) (hβ : β ∈ PSet Ω (m + 1) m ξ) :
    β ≤ star Ω n m ξ :=
  Order.lt_add_one_iff.1
    (K_PSet_lt L (Order.add_one_le_of_lt (star_lt L hξ)) (star_spec L hξ) β hβ)

theorem star_mem_PSet {ξ : Ordinal.{0}} (hξ : Tp Ω n m ξ) :
    star Ω n m ξ = 0 ∨ star Ω n m ξ ∈ PSet Ω (m + 1) m ξ := by
  by_contra hcon
  obtain ⟨h0, hnot⟩ := not_or.1 hcon
  have hlt : ∀ β ∈ PSet Ω (m + 1) m ξ, β < star Ω n m ξ := fun β hβ =>
    lt_of_le_of_ne (le_star_of_PSet L hξ hβ) (fun he => hnot (he ▸ hβ))
  have hK := K_of_PSet L hξ hlt
  rcases zero_or_succ_or_isSuccLimit (star Ω n m ξ) with h | ⟨s, hs⟩ | hlim
  · exact h0 h
  · have hmem : C Ω n m 0 (s + 1) ξ := by rw [← Order.succ_eq_add_one, hs]; exact hK
    have : star Ω n m ξ ≤ s := csInf_le' (s := {δ | C Ω n m 0 (δ + 1) ξ}) hmem
    exact absurd this (not_le.2 (by rw [← hs]; exact Order.lt_succ s))
  · obtain ⟨δ', hδ', h'⟩ := Hull.exists_lt_of_isSuccLimit_beta hlim hK
    have : star Ω n m ξ ≤ δ' := csInf_le' (s := {δ | C Ω n m 0 (δ + 1) ξ})
      (h'.mono le_rfl (Order.lt_add_one_iff.2 le_rfl).le)
    exact absurd this (not_le.2 hδ')

end Kchar

/-! ### `α*ₘ` at the limit: Remark 2.25.3 and Definition 2.23 -/

section StarLim

variable (L : Ladder Ω)
include L

theorem le_starLim {m : ℕ} {ξ β : Ordinal.{0}} (hξ : TLim Ω (m + 1) ξ)
    (hβ : β ∈ PSet Ω (m + 1) m ξ) : β ≤ starLim Ω m ξ := by
  obtain ⟨n₀, h⟩ := TLim_eventually L hξ
  rw [starLim_eq L (h n₀ le_rfl).1 (h n₀ le_rfl).2]
  exact le_star_of_PSet L (h n₀ le_rfl).2 hβ

theorem starLim_mem {m : ℕ} {ξ : Ordinal.{0}} (hξ : TLim Ω (m + 1) ξ) :
    starLim Ω m ξ = 0 ∨ starLim Ω m ξ ∈ PSet Ω (m + 1) m ξ := by
  obtain ⟨n₀, h⟩ := TLim_eventually L hξ
  rw [starLim_eq L (h n₀ le_rfl).1 (h n₀ le_rfl).2]
  exact star_mem_PSet L (h n₀ le_rfl).2

/-- **Remark 2.25.3**: `α*ₘ = max(Subτₘ₊₁(α) ∩ P ∩ [Ωₘ, Ωₘ₊₁) ∪ {0})` for `α ∈ Tₘ₊₁`. -/
theorem starLim_isGreatest {m : ℕ} {ξ : Ordinal.{0}} (hξ : TLim Ω (m + 1) ξ) :
    IsGreatest (insert 0 (PSet Ω (m + 1) m ξ)) (starLim Ω m ξ) := by
  refine ⟨?_, fun β hβ => ?_⟩
  · rcases starLim_mem L hξ with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rcases hβ with rfl | hβ
    · exact zero_le
    · exact le_starLim L hξ hβ

theorem starLim_mono {m : ℕ} {a b : Ordinal.{0}} (ha : TLim Ω (m + 1) a)
    (hb : TLim Ω (m + 1) b) (hsub : PSet Ω (m + 1) m a ⊆ PSet Ω (m + 1) m b) :
    starLim Ω m a ≤ starLim Ω m b := by
  rcases starLim_mem L ha with h | h
  · rw [h]; exact zero_le
  · exact le_starLim L hb (hsub h)

theorem starLim_le_self {m : ℕ} {ρ : Ordinal.{0}} (hρ : TLim Ω (m + 1) ρ)
    (hρ' : ρ < Ω (m + 1)) : starLim Ω m ρ ≤ ρ := by
  rcases starLim_mem L hρ with h | h
  · rw [h]; exact zero_le
  · exact Sub.le_of_lt_Omega L h.1 hρ'

/-- `ϑₘ(ζ)* = ϑₘ(ζ)`. -/
theorem starLim_thetaLim {m : ℕ} {ζ : Ordinal.{0}} (hζ : ζ < thetaLimSup Ω (m + 1)) :
    starLim Ω m (thetaLim Ω m ζ) = thetaLim Ω m ζ := by
  have hlt := thetaLim_lt L hζ
  have hT : TLim Ω (m + 1) (thetaLim Ω m ζ) := TLim.lowΩ hlt
  exact le_antisymm (starLim_le_self L hT hlt)
    (le_starLim L hT (PSet_self (thetaLim_principal L m ζ) (Omega_le_thetaLim L m ζ) hlt))

theorem starLim_add_le {m : ℕ} {a b : Ordinal.{0}} (ha : TLim Ω (m + 1) a)
    (hb : TLim Ω (m + 1) b) : starLim Ω m (a + b) ≤ max (starLim Ω m a) (starLim Ω m b) := by
  rcases starLim_mem L (TLim.add ha hb) with h | h
  · rw [h]; exact zero_le
  · obtain ⟨hs, hP, h1, h2⟩ := h
    rcases Sub.add_cases L hs with e | hs | hs
    · rw [e] at hP h1 h2 ⊢
      rcases principal_add_cases hP with e' | e'
      · rw [e'] at hP h1 h2 ⊢
        exact le_max_of_le_left (le_starLim L ha (PSet_self hP h1 h2))
      · rw [e'] at hP h1 h2 ⊢
        exact le_max_of_le_right (le_starLim L hb (PSet_self hP h1 h2))
    · exact le_max_of_le_left (le_starLim L ha ⟨hs, hP, h1, h2⟩)
    · exact le_max_of_le_right (le_starLim L hb ⟨hs, hP, h1, h2⟩)

/-- Closure of `Tᵢ` under taking normal-form pieces. -/
theorem TLim_of_summands_subset {i : ℕ} {a ξ : Ordinal.{0}} (hξ : TLim Ω i ξ)
    (hS : ∀ e, Summand e a → Summand e ξ) : TLim Ω i a :=
  of_summands (TLim Ω i) (TLim.lowΩ (L.pos i)) (fun _ _ => TLim.add) a
    fun e he => TLim_summand L hξ e (hS e he)

theorem starLim_le_of_summands {m : ℕ} {a ξ : Ordinal.{0}} (hξ : TLim Ω (m + 1) ξ)
    (hS : ∀ e, Summand e a → Summand e ξ) : starLim Ω m a ≤ starLim Ω m ξ :=
  starLim_mono L (TLim_of_summands_subset L hξ hS) hξ fun _ hβ =>
    ⟨Sub.of_summands_subset L hS hβ.1 hβ.2.1
      ((L.pos m).trans_le hβ.2.2.1).ne', hβ.2⟩

/-- Wilken's `Pₘ`-form (nested `ϑₘ`-subterms included): every element of `Pₘ(ξ)` is `≤ ξ*ₘ`. -/
theorem le_starLim_of_P {m : ℕ} {ξ β : Ordinal.{0}} (hs : Sub Ω m β ξ)
    (hP : IsPrincipal (· + ·) β) (h1 : Ω m ≤ β) (h2 : β < Ω (m + 1)) :
    TLim Ω (m + 1) ξ → β ≤ starLim Ω m ξ := by
  induction hs with
  | refl => exact fun hξ => le_starLim L hξ (PSet_self hP h1 h2)
  | @summand α e he _ _ ih =>
    intro hξ
    refine (ih (TLim_summand L hξ e he)).trans (starLim_mono L (TLim_summand L hξ e he) hξ ?_)
    exact fun γ hγ => ⟨Sub.of_summand he hγ.1, hγ.2⟩
  | @app k ζ hk hζ _ ih =>
    intro hξ
    rcases hk.lt_or_eq with hk' | rfl
    · have hζT : TLim Ω (m + 1) ζ := TLim_theta_inv L hξ (Nat.succ_le_of_lt hk') hζ
      exact (ih hζT).trans (starLim_mono L hζT hξ fun γ hγ =>
        ⟨Sub.app (Nat.succ_le_of_lt hk') hζ hγ.1, hγ.2⟩)
    · have hζT : TLim Ω (m + 1) ζ := ((lt_thetaLimSup_iff_TLim L).1 hζ).1
      rw [starLim_thetaLim L hζ]
      exact ((ih hζT).trans_lt (starLim_lt_thetaLim L hζ)).le

/-- **Definition 2.23**: `α*ₘ = max(Pₘ(α) ∪ {0})` with Wilken's `Pₘ(α) = Subτₘ(α) ∩ P ∩
[Ωₘ, Ωₘ₊₁)`. -/
theorem starLim_isGreatest_P {m : ℕ} {ξ : Ordinal.{0}} (hξ : TLim Ω (m + 1) ξ) :
    IsGreatest (insert 0 (PSet Ω m m ξ)) (starLim Ω m ξ) := by
  refine ⟨?_, fun β hβ => ?_⟩
  · rcases starLim_mem L hξ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Sub.mono (Nat.le_succ m) h.1, h.2⟩
  · rcases hβ with rfl | ⟨hs, hP, h1, h2⟩
    · exact zero_le
    · exact le_starLim_of_P L hs hP h1 h2 hξ

end StarLim

/-! ### The split `ξ = Δ + η` (Convention 2.28) -/

theorem summand_of_summand_mod {o ξ e : Ordinal.{0}} (h : Summand e (ξ % ω ^ o)) :
    Summand e ξ := by
  have hlt : e < o := by
    have h1 := (summand_le h).trans_lt (mod_lt ξ (opow_ne_zero o omega0_ne_zero))
    exact (opow_lt_opow_iff_right one_lt_omega0).1 h1
  have hdvd : ω ^ (e + 1) ∣ ω ^ o :=
    ⟨ω ^ (o - (e + 1)), by rw [← opow_add, Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt hlt)]⟩
  unfold Summand at h ⊢
  rwa [mod_mod_of_dvd ξ hdvd] at h

theorem summand_of_summand_div {o ξ e : Ordinal.{0}} (h : Summand e (ω ^ o * (ξ / ω ^ o))) :
    Summand e ξ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ω ^ o * (ξ / ω ^ o) := ⟨_, rfl⟩
  rw [← hΔ] at h
  have hpos : (0 : Ordinal.{0}) < ω ^ e := opow_pos _ omega0_pos
  have hoe : o ≤ e := by
    by_contra hlt
    have hdvd : ω ^ (e + 1) ∣ Δ := by
      rw [hΔ]
      refine dvd_trans ⟨ω ^ (o - (e + 1)), ?_⟩ (dvd_mul_right _ _)
      rw [← opow_add, Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt (not_le.1 hlt))]
    unfold Summand at h
    rw [dvd_iff_mod_eq_zero.1 hdvd] at h
    exact absurd h (not_le.2 hpos)
  have hη : ξ % ω ^ o < ω ^ (e + 1) :=
    (mod_lt ξ (opow_ne_zero o omega0_ne_zero)).trans_le
      (opow_le_opow_right omega0_pos (hoe.trans le_self_add))
  have hr : Δ % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt _ (opow_ne_zero _ omega0_ne_zero)
  have key : ξ % ω ^ (e + 1) = Δ % ω ^ (e + 1) + ξ % ω ^ o := by
    calc ξ % ω ^ (e + 1) = (Δ + ξ % ω ^ o) % ω ^ (e + 1) := by rw [hΔ, div_add_mod ξ (ω ^ o)]
      _ = (ω ^ (e + 1) * (Δ / ω ^ (e + 1)) + (Δ % ω ^ (e + 1) + ξ % ω ^ o)) % ω ^ (e + 1) := by
          rw [← add_assoc, div_add_mod Δ (ω ^ (e + 1))]
      _ = Δ % ω ^ (e + 1) + ξ % ω ^ o := by
          rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hη)]
  unfold Summand at h ⊢
  rw [key]
  exact h.trans le_self_add

section Split

variable (L : Ladder Ω)
include L

theorem Ladder.eq_opow (m : ℕ) : ∃ o : Ordinal.{0}, ω ^ o = Ω m := by
  obtain ⟨o, ho⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 (L.principal m)).resolve_left
    (L.pos m).ne'
  exact ⟨o, ho⟩

/-- `Δ = Ωₘ₊₁ · (ξ / Ωₘ₊₁)` and `η = ξ % Ωₘ₊₁` consist of normal-form summands of `ξ`. -/
theorem summand_split {m : ℕ} {ξ e : Ordinal.{0}} :
    (Summand e (Ω m * (ξ / Ω m)) → Summand e ξ) ∧ (Summand e (ξ % Ω m) → Summand e ξ) := by
  obtain ⟨o, ho⟩ := Ladder.eq_opow L m
  rw [← ho]
  exact ⟨summand_of_summand_div, summand_of_summand_mod⟩

/-- `η < ϑₘ(Δ + η)`: the `Ωₘ₊₁`-remainder of the argument lies below the value. -/
theorem mod_lt_thetaLim {m : ℕ} {ξ : Ordinal.{0}} (hξ : ξ < thetaLimSup Ω (m + 1)) :
    ξ % Ω (m + 1) < thetaLim Ω m ξ := by
  obtain ⟨n₀, h⟩ := thetaLim_eventually L hξ
  obtain ⟨hm, hT, he⟩ := h n₀ le_rfl
  rw [he]
  have hθ := theta_lt_of_Tp L hm hT
  have hmem := self_mem hm hθ
  have hη : C Ω n₀ m ξ (theta Ω n₀ m ξ) (ξ % Ω (m + 1)) :=
    mem_of_summands L fun e he' =>
      summand_mem L hm hmem e ((summand_split L (m := m + 1)).2 he')
  exact (lt_theta_iff hm hθ).2 ⟨hη, mod_lt ξ (L.pos (m + 1)).ne'⟩

end Split

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.mem_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.PSet_self
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.trans
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.mono
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.of_summand
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.le_of_lt_Omega
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.add_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.app_cases
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.TLim_of
#print axioms LogicUnity.CrossRepo.Wilken2021.Sub.of_summands_subset
#print axioms LogicUnity.CrossRepo.Wilken2021.sub_finite
#print axioms LogicUnity.CrossRepo.Wilken2021.PSet_finite
#print axioms LogicUnity.CrossRepo.Wilken2021.K_PSet_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.K_of_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.mem_K_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.le_star_of_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.star_mem_PSet
#print axioms LogicUnity.CrossRepo.Wilken2021.le_starLim
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_isGreatest
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_mono
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_le_self
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_thetaLim
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_add_le
#print axioms LogicUnity.CrossRepo.Wilken2021.TLim_of_summands_subset
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_le_of_summands
#print axioms LogicUnity.CrossRepo.Wilken2021.le_starLim_of_P
#print axioms LogicUnity.CrossRepo.Wilken2021.starLim_isGreatest_P
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_of_summand_mod
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_of_summand_div
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.eq_opow
#print axioms LogicUnity.CrossRepo.Wilken2021.summand_split
#print axioms LogicUnity.CrossRepo.Wilken2021.mod_lt_thetaLim
