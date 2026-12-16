import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Wilken 2021, §2.1.1: cardinal ladders and the Skolem hulls `Cⁿₘ(α, β)`

Clean-room, ordinal-only formalization of the support framework of Wilken,
*Pure Σ₂-elementarity beyond the core* (2021), Definition 2.1 (= 3.1 of [55]).

* `Ladder Ω` packages exactly what §2.1 assumes of `Ω₀ := τ < Ω₁ < Ω₂ < …`:
  `Ω₀` is positive and additively principal (Wilken: `τ ∈ E₁`), each `Ωₘ₊₁` is
  (the initial ordinal of) an uncountable regular cardinal, and
  `card Ωₘ < card Ωₘ₊₁`.
* `Hull Ω n m H g α β` is the inductively defined set `Cⁿₘ(α, β)`, with the
  already-constructed higher collapses `ϑⁿₖ` (`m < k < n`) passed as `H` and the
  collapse under construction `ϑⁿₘ` passed as `g` (only used below `α`).

Proved here (all unconditional on `Ladder`):
* `Hull.mono` — Lemma 2.2(b);
* `Hull.exists_lt_of_isSuccLimit_alpha`, `Hull.exists_lt_of_isSuccLimit_beta`,
  `Hull.exists_of_iSup` — Lemma 2.2(c) (and its ℕ-chain form);
* `Hull.exists_bound` — the content of Lemma 2.2(d) actually used later:
  `Cⁿₘ(α, β) ∩ Ωₘ₊₁` is bounded below `Ωₘ₊₁` for every `β < Ωₘ₊₁`
  (via `#Cⁿₘ(α, β) < card Ωₘ₊₁` and regularity).
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-- The hypotheses of Wilken 2021 §2.1 on the sequence `Ω₀ = τ, Ω₁, Ω₂, …`. -/
structure Ladder (Ω : ℕ → Ordinal.{0}) : Prop where
  zero_pos : 0 < Ω 0
  principal_zero : IsPrincipal (· + ·) (Ω 0)
  card_ord : ∀ m, (Ω (m + 1)).card.ord = Ω (m + 1)
  regular : ∀ m, (Ω (m + 1)).card.IsRegular
  aleph0_lt : ∀ m, ℵ₀ < (Ω (m + 1)).card
  card_lt : ∀ m, (Ω m).card < (Ω (m + 1)).card

namespace Ladder

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

theorem lt_succ (m : ℕ) : Ω m < Ω (m + 1) := by
  by_contra h
  exact (L.card_lt m).not_ge (Ordinal.card_le_card (not_lt.1 h))

theorem strictMono : StrictMono Ω := strictMono_nat_of_lt_succ L.lt_succ

theorem pos (m : ℕ) : 0 < Ω m :=
  L.zero_pos.trans_le (L.strictMono.monotone (Nat.zero_le m))

theorem principal (m : ℕ) : IsPrincipal (· + ·) (Ω m) := by
  cases m with
  | zero => exact L.principal_zero
  | succ k =>
    rw [← L.card_ord k]
    exact isPrincipal_add_ord (L.regular k).aleph0_le

theorem card_lt_of_lt {m : ℕ} {β : Ordinal.{0}} (h : β < Ω (m + 1)) :
    β.card < (Ω (m + 1)).card := by
  rw [← L.card_ord m] at h
  exact lt_ord.1 h

theorem cof_eq (m : ℕ) : (Ω (m + 1)).cof = (Ω (m + 1)).card := by
  have h := (L.regular m).cof_ord
  rwa [L.card_ord m] at h

theorem one_lt (m : ℕ) : 1 < Ω (m + 1) := by
  rw [← L.card_ord m, ← Cardinal.ord_one, Cardinal.ord_lt_ord]
  exact (Cardinal.one_lt_aleph0).trans (L.aleph0_lt m)

theorem add_one_lt {m : ℕ} {β : Ordinal.{0}} (h : β < Ω (m + 1)) : β + 1 < Ω (m + 1) :=
  L.principal (m + 1) h (L.one_lt m)

/-- Countable suprema stay below `Ωₘ₊₁` (uncountable cofinality). -/
theorem iSup_nat_lt {m : ℕ} {f : ℕ → Ordinal.{0}} (hf : ∀ i, f i < Ω (m + 1)) :
    ⨆ i, f i < Ω (m + 1) := by
  apply iSup_lt_of_lt_cof _ hf
  rw [L.cof_eq m, Cardinal.mk_nat]
  exact L.aleph0_lt m

end Ladder

/-- Wilken 2021, Definition 2.1: the Skolem hull `Cⁿₘ(α, β)`.  `H k` plays the
role of `ϑⁿₖ` for `m < k < n` and `g` the role of `ϑⁿₘ` (applied only below `α`). -/
inductive Hull (Ω : ℕ → Ordinal.{0}) (n m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0})
    (g : Ordinal.{0} → Ordinal.{0}) (α β : Ordinal.{0}) : Ordinal.{0} → Prop
  | lowΩ {ξ : Ordinal.{0}} : ξ < Ω m → Hull Ω n m H g α β ξ
  | lowβ {ξ : Ordinal.{0}} : ξ < β → Hull Ω n m H g α β ξ
  | add {ξ η : Ordinal.{0}} : Hull Ω n m H g α β ξ → Hull Ω n m H g α β η →
      Hull Ω n m H g α β (ξ + η)
  | high {k : ℕ} {ξ : Ordinal.{0}} : m < k → k < n → ξ < Ω (k + 2) →
      Hull Ω n m H g α β ξ → Hull Ω n m H g α β (H k ξ)
  | self {ξ : Ordinal.{0}} : ξ < α → Hull Ω n m H g α β ξ → Hull Ω n m H g α β (g ξ)

namespace Hull

variable {Ω : ℕ → Ordinal.{0}} {n m : ℕ} {H H' : ℕ → Ordinal.{0} → Ordinal.{0}}
  {g g' : Ordinal.{0} → Ordinal.{0}} {α α' β β' x : Ordinal.{0}}

theorem zero_mem (L : Ladder Ω) : Hull Ω n m H g α β 0 := lowΩ (L.pos m)

/-- Lemma 2.2(b): monotonicity in both arguments. -/
theorem mono (hα : α ≤ α') (hβ : β ≤ β') (h : Hull Ω n m H g α β x) :
    Hull Ω n m H g α' β' x := by
  induction h with
  | lowΩ h => exact lowΩ h
  | lowβ h => exact lowβ (h.trans_le hβ)
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | high hk hn hξ _ ih => exact high hk hn hξ ih
  | self hξ _ ih => exact self (hξ.trans_le hα) ih

/-- The hull only depends on `H k` for `k > m` and on `g` below `α`. -/
theorem congr (hH : ∀ k, m < k → H k = H' k) (hg : ∀ ξ < α, g ξ = g' ξ)
    (h : Hull Ω n m H g α β x) : Hull Ω n m H' g' α β x := by
  induction h with
  | lowΩ h => exact lowΩ h
  | lowβ h => exact lowβ h
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂
  | high hk hn hξ _ ih => rw [hH _ hk]; exact high hk hn hξ ih
  | self hξ _ ih => rw [hg _ hξ]; exact self hξ ih

theorem congr_iff (hH : ∀ k, m < k → H k = H' k) (hg : ∀ ξ < α, g ξ = g' ξ) :
    Hull Ω n m H g α β x ↔ Hull Ω n m H' g' α β x :=
  ⟨congr hH hg, congr (fun k hk => (hH k hk).symm) (fun ξ hξ => (hg ξ hξ).symm)⟩

/-- Lemma 2.2(c), first half: continuity in `α` at limits. -/
theorem exists_lt_of_isSuccLimit_alpha (hα : Order.IsSuccLimit α)
    (h : Hull Ω n m H g α β x) : ∃ γ < α, Hull Ω n m H g γ β x := by
  induction h with
  | lowΩ h => exact ⟨0, hα.bot_lt, lowΩ h⟩
  | lowβ h => exact ⟨0, hα.bot_lt, lowβ h⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨γ₁, h₁, m₁⟩ := ih₁
    obtain ⟨γ₂, h₂, m₂⟩ := ih₂
    exact ⟨max γ₁ γ₂, max_lt h₁ h₂,
      add (m₁.mono (le_max_left _ _) le_rfl) (m₂.mono (le_max_right _ _) le_rfl)⟩
  | high hk hn hξ _ ih =>
    obtain ⟨γ, hγ, mγ⟩ := ih
    exact ⟨γ, hγ, high hk hn hξ mγ⟩
  | @self ξ hξ _ ih =>
    obtain ⟨γ, hγ, mγ⟩ := ih
    refine ⟨max γ (Order.succ ξ), max_lt hγ (hα.succ_lt hξ),
      self ((Order.lt_succ ξ).trans_le (le_max_right _ _)) (mγ.mono (le_max_left _ _) le_rfl)⟩

/-- Lemma 2.2(c), second half: continuity in `β` at limits. -/
theorem exists_lt_of_isSuccLimit_beta (hβ : Order.IsSuccLimit β)
    (h : Hull Ω n m H g α β x) : ∃ δ < β, Hull Ω n m H g α δ x := by
  induction h with
  | lowΩ h => exact ⟨0, hβ.bot_lt, lowΩ h⟩
  | @lowβ ξ h => exact ⟨Order.succ ξ, hβ.succ_lt h, lowβ (Order.lt_succ ξ)⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨δ₁, h₁, m₁⟩ := ih₁
    obtain ⟨δ₂, h₂, m₂⟩ := ih₂
    exact ⟨max δ₁ δ₂, max_lt h₁ h₂,
      add (m₁.mono le_rfl (le_max_left _ _)) (m₂.mono le_rfl (le_max_right _ _))⟩
  | high hk hn hξ _ ih =>
    obtain ⟨δ, hδ, mδ⟩ := ih
    exact ⟨δ, hδ, high hk hn hξ mδ⟩
  | self hξ _ ih =>
    obtain ⟨δ, hδ, mδ⟩ := ih
    exact ⟨δ, hδ, self hξ mδ⟩

/-- Continuity in `β` along a monotone `ℕ`-chain (used for the collapsing lemma). -/
theorem exists_of_iSup {b : ℕ → Ordinal.{0}} (hb : Monotone b)
    (h : Hull Ω n m H g α (⨆ i, b i) x) : ∃ i, Hull Ω n m H g α (b i) x := by
  induction h with
  | lowΩ h => exact ⟨0, lowΩ h⟩
  | lowβ h =>
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.1 h
    exact ⟨i, lowβ hi⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨i, mi⟩ := ih₁
    obtain ⟨j, mj⟩ := ih₂
    exact ⟨max i j, add (mi.mono le_rfl (hb (le_max_left _ _)))
      (mj.mono le_rfl (hb (le_max_right _ _)))⟩
  | high hk hn hξ _ ih =>
    obtain ⟨i, mi⟩ := ih
    exact ⟨i, high hk hn hξ mi⟩
  | self hξ _ ih =>
    obtain ⟨i, mi⟩ := ih
    exact ⟨i, self hξ mi⟩

/-! ### Cardinality: the hull is built in `ω` stages of size `< card Ωₘ₊₁` -/

/-- One closure step (a superset of the hull rules, enough for an upper bound). -/
def step (H : ℕ → Ordinal.{0} → Ordinal.{0}) (g : Ordinal.{0} → Ordinal.{0})
    (S : Set Ordinal.{0}) : Set Ordinal.{0} :=
  S ∪ range (fun p : S × S => (p.1 : Ordinal.{0}) + p.2) ∪
    range (fun p : ULift.{1} ℕ × S => H p.1.down p.2) ∪ range (fun x : S => g x)

/-- The stages `S₀ = Ωₘ ∪ β`, `Sₖ₊₁ = step Sₖ`. -/
def stage (Ω : ℕ → Ordinal.{0}) (m : ℕ) (H : ℕ → Ordinal.{0} → Ordinal.{0})
    (g : Ordinal.{0} → Ordinal.{0}) (β : Ordinal.{0}) : ℕ → Set Ordinal.{0}
  | 0 => Iio (Ω m) ∪ Iio β
  | k + 1 => step H g (stage Ω m H g β k)

theorem subset_step {S : Set Ordinal.{0}} : S ⊆ step H g S :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

theorem stage_mono : Monotone (stage Ω m H g β) :=
  monotone_nat_of_le_succ fun _ => subset_step

theorem subset_iUnion_stage (h : Hull Ω n m H g α β x) :
    ∃ k, x ∈ stage Ω m H g β k := by
  induction h with
  | lowΩ h => exact ⟨0, Or.inl h⟩
  | lowβ h => exact ⟨0, Or.inr h⟩
  | @add ξ η _ _ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    refine ⟨max i j + 1, Or.inl (Or.inl (Or.inr ⟨(⟨ξ, ?_⟩, ⟨η, ?_⟩), rfl⟩))⟩
    · exact stage_mono (le_max_left i j) hi
    · exact stage_mono (le_max_right i j) hj
  | @high k ξ _ _ _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, Or.inl (Or.inr ⟨(⟨k⟩, ⟨ξ, hi⟩), rfl⟩)⟩
  | @self ξ _ _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, Or.inr ⟨⟨ξ, hi⟩, rfl⟩⟩

theorem mk_step_lt {κ : Cardinal.{1}} (hκ : ℵ₀ < κ) {S : Set Ordinal.{0}} (hS : #S < κ) :
    #(step H g S) < κ := by
  have h0 : ℵ₀ ≤ κ := hκ.le
  have hprod : #(S × S) < κ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact mul_lt_of_lt h0 hS hS
  have hnat : #(ULift.{1} ℕ × S) < κ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact mul_lt_of_lt h0 hκ hS
  unfold step
  refine (mk_union_le _ _).trans_lt (add_lt_of_lt h0 ?_ (mk_range_le.trans_lt hS))
  refine (mk_union_le _ _).trans_lt (add_lt_of_lt h0 ?_ (mk_range_le.trans_lt hnat))
  exact (mk_union_le _ _).trans_lt (add_lt_of_lt h0 hS (mk_range_le.trans_lt hprod))

theorem mk_stage_lt (L : Ladder Ω) (hβ : β < Ω (m + 1)) (k : ℕ) :
    #(stage Ω m H g β k) < Cardinal.lift.{1} (Ω (m + 1)).card := by
  have hκ : ℵ₀ < Cardinal.lift.{1} (Ω (m + 1)).card := aleph0_lt_lift.2 (L.aleph0_lt m)
  induction k with
  | zero =>
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le ?_ ?_)
    · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]; exact L.card_lt m
    · rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]; exact L.card_lt_of_lt hβ
  | succ k ih => exact mk_step_lt hκ ih

/-- Lemma 2.2(d), in the form used for collapsing: for `β < Ωₘ₊₁` the part of
`Cⁿₘ(α, β)` below `Ωₘ₊₁` is bounded strictly below `Ωₘ₊₁`. -/
theorem exists_bound (L : Ladder Ω) (hβ : β < Ω (m + 1)) :
    ∃ γ < Ω (m + 1), ∀ x, Hull Ω n m H g α β x → x < Ω (m + 1) → x < γ := by
  let s : ℕ → Set Ordinal.{0} := fun k => stage Ω m H g β k ∩ Iio (Ω (m + 1))
  have hs : ∀ k, sSup (s k) < Ω (m + 1) := by
    intro k
    apply Ordinal.sSup_lt_of_lt_cof _ (fun i hi => hi.2)
    rw [← Ordinal.lift_cof, L.cof_eq m]
    exact (mk_le_mk_of_subset inter_subset_left).trans_lt (mk_stage_lt L hβ k)
  refine ⟨⨆ k, Order.succ (sSup (s k)), L.iSup_nat_lt fun k => ?_, ?_⟩
  · rw [Order.succ_eq_add_one]; exact L.add_one_lt (hs k)
  · intro x hx hxΩ
    obtain ⟨k, hk⟩ := subset_iUnion_stage hx
    have hb : BddAbove (s k) := ⟨Ω (m + 1), fun i hi => (mem_Iio.1 hi.2).le⟩
    refine lt_of_lt_of_le ?_ (Ordinal.le_iSup _ k)
    exact Order.lt_succ_iff.2 (le_csSup hb ⟨hk, hxΩ⟩)

end Hull

end LogicUnity.CrossRepo.Wilken2021

#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.lt_succ
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.strictMono
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.pos
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.principal
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.card_lt_of_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.cof_eq
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.one_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.add_one_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Ladder.iSup_nat_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.zero_mem
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.mono
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.congr
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.congr_iff
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.exists_lt_of_isSuccLimit_alpha
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.exists_lt_of_isSuccLimit_beta
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.exists_of_iSup
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.subset_iUnion_stage
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.mk_step_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.mk_stage_lt
#print axioms LogicUnity.CrossRepo.Wilken2021.Hull.exists_bound
