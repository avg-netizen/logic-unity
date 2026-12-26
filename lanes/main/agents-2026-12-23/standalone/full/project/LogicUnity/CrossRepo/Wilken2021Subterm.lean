-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021Subterm; 167 of 491 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1109, which presents the file).
import LogicUnity.CrossRepo.Wilken2021LimCompare

/-! # Wilken2021Subterm

16 of the 35 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`Sub`, `PSet`, `Sub.le_of_lt_Omega`, `Sub.add_cases`, `Sub.app_cases`, `Sub.of_summands_subset`,
`starLim_isGreatest`.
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

end StarLim

end LogicUnity.CrossRepo.Wilken2021
