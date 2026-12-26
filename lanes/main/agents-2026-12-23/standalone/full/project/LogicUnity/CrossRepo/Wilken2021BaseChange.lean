-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021BaseChange; 120 of 551 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1112, which presents the file).
import LogicUnity.CrossRepo.Wilken2021FineLex
import LogicUnity.CrossRepo.Wilken2021Subterm

/-! # Wilken2021BaseChange

11 of the 32 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`add_lt_principal_iff`, `not_principal_add`, `summand_lift_end`, `lt_split_iff`, `cmp_split`,
`eq_iff_of_lt_iff`, `lt_Omega_iff_of_level`, `starLim_lt_iff'`, `le_starLim_iff'`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

/-! ### Ordinal arithmetic -/

theorem add_lt_principal_iff {a b c : Ordinal.{0}} (hc : IsPrincipal (· + ·) c) :
    a + b < c ↔ a < c ∧ b < c :=
  ⟨fun h => ⟨le_self_add.trans_lt h, le_add_self.trans_lt h⟩, fun h => hc h.1 h.2⟩

theorem not_principal_add {a p : Ordinal.{0}} (_ha : a ≠ 0) (hp : p ≠ 0) (hpa : p ≤ a) :
    ¬ IsPrincipal (· + ·) (a + p) := by
  intro h
  have h1 : a < a + p := lt_add_of_pos_right a (pos_iff_ne_zero.2 hp)
  exact lt_irrefl _ (h h1 (hpa.trans_lt h1))

theorem summand_add_opow (x g : Ordinal.{0}) : Summand g (x + ω ^ g) := by
  unfold Summand
  rw [add_mod_opow_succ ((opow_lt_opow_iff_right one_lt_omega0).2 (Order.lt_add_one_iff.2 le_rfl))]
  exact le_add_self

/-- The summands of a principal `p` are summands of `x + p`. -/
theorem summand_lift_end {x p e : Ordinal.{0}} (hP : IsPrincipal (· + ·) p) (h0 : p ≠ 0)
    (he : Summand e p) : Summand e (x + p) := by
  obtain ⟨g, rfl⟩ := principal_eq_opow hP h0
  rw [eq_of_summand_opow he]
  exact summand_add_opow x g

/-- A principal `x` against a normal form `β = b + q`: `x < β ↔ x ≤ b` and `β < x ↔ b < x`. -/
theorem lt_split_iff {x b q β : Ordinal.{0}} (hx : IsPrincipal (· + ·) x) (hs : IsLastSplit b q β)
    (hb : b ≠ 0) : (x < β ↔ x ≤ b) ∧ (β < x ↔ b < x) := by
  have hqb : q ≤ b := le_of_dvd hb hs.2.2.2
  have hq0 : 0 < q := pos_iff_ne_zero.2 hs.2.2.1
  rw [hs.1]
  refine ⟨⟨fun h => ?_, fun h => h.trans_lt (lt_add_of_pos_right b hq0)⟩,
    ⟨fun h => le_self_add.trans_lt h, fun h => hx h (hqb.trans_lt h)⟩⟩
  by_contra hc
  have hc' : b < x := not_le.1 hc
  exact lt_irrefl _ ((hx hc' (hqb.trans_lt hc')).trans h)

theorem add_lt_add_of_lt_principal {a p b q : Ordinal.{0}} (hq : IsPrincipal (· + ·) q)
    (hpq : p < q) : a + p < b + q ↔ a < b + q := by
  refine ⟨fun h => le_self_add.trans_lt h, fun h => ?_⟩
  rcases lt_or_ge a b with hab | hab
  · have e := Ordinal.add_sub_cancel_of_le hab.le
    calc a + p < a + ((b - a) + q) := (add_lt_add_iff_left a).2 (hpq.trans_le le_add_self)
      _ = b + q := by rw [← add_assoc, e]
  · have e := Ordinal.add_sub_cancel_of_le hab
    have hu : a - b < q := by
      have : b + (a - b) < b + q := by rw [e]; exact h
      exact (add_lt_add_iff_left b).1 this
    calc a + p = b + ((a - b) + p) := by rw [← add_assoc, e]
      _ < b + q := (add_lt_add_iff_left b).2 (hq hu hpq)

/-- Comparison of two normal forms `α = a + p`, `β = b + q` through their last summands. -/
theorem cmp_split {a p α b q β : Ordinal.{0}} (ha : IsLastSplit a p α) (hb : IsLastSplit b q β) :
    α < β ↔ (p = q ∧ a < b) ∨ (p < q ∧ a < β) ∨ (q < p ∧ α ≤ b) := by
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · have key : α < β ↔ a < β := by
      rw [ha.1, hb.1]; exact add_lt_add_of_lt_principal hb.2.1 hpq
    rw [key]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨hpq, h⟩)
    · rintro (⟨e, -⟩ | ⟨-, h⟩ | ⟨h, -⟩)
      · exact absurd e hpq.ne
      · exact h
      · exact absurd h (lt_asymm hpq)
  · have key : α < β ↔ a < b := by
      rw [ha.1, hb.1]
      constructor
      · intro h
        by_contra hc
        exact (not_lt.2 (add_le_add (not_lt.1 hc) (le_refl p))) h
      · intro h
        exact (dvd_add_le ha.2.2.2 hb.2.2.2 h).trans_lt
          (lt_add_of_pos_right b (pos_iff_ne_zero.2 ha.2.2.1))
    rw [key]
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
  · have hba : β < α ↔ b < α := by
      rw [ha.1, hb.1]; exact add_lt_add_of_lt_principal ha.2.1 hpq
    have hne : α ≠ β := fun e => by
      subst e; exact hpq.ne (ha.unique hb).2.symm
    have key : α < β ↔ α ≤ b := by
      rw [← not_lt, ← hba]
      exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) hne⟩
    rw [key]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨hpq, h⟩)
    · rintro (⟨e, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd e.symm hpq.ne
      · exact absurd h (lt_asymm hpq)
      · exact h

theorem eq_iff_of_lt_iff {x y x' y' : Ordinal.{0}} (h1 : x < y ↔ x' < y') (h2 : y < x ↔ y' < x') :
    x = y ↔ x' = y' := by
  constructor
  · intro e; subst e
    exact le_antisymm (not_lt.1 fun h => lt_irrefl x (h2.2 h)) (not_lt.1 fun h => lt_irrefl x (h1.2 h))
  · intro e; subst e
    exact le_antisymm (not_lt.1 fun h => lt_irrefl x' (h2.1 h)) (not_lt.1 fun h => lt_irrefl x' (h1.1 h))

section OneLadder

variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)

include L

theorem lt_Omega_iff_of_level {k j : ℕ} {x : Ordinal.{0}} (h1 : Ω k ≤ x) (h2 : x < Ω (k + 1)) :
    x < Ω j ↔ k < j := by
  constructor
  · intro h
    by_contra hjk
    exact absurd ((L.strictMono.monotone (not_lt.1 hjk)).trans h1) (not_le.2 h)
  · intro h
    exact h2.trans_le (L.strictMono.monotone (by omega))

/-- `ξ*ₖ < γ` iff every element of `Pₖ(ξ)` is below `γ` (`γ > 0`). -/
theorem starLim_lt_iff' {k : ℕ} {ξ γ : Ordinal.{0}} (hξ : TLim Ω (k + 1) ξ) (hγ : 0 < γ) :
    starLim Ω k ξ < γ ↔ ∀ β ∈ PSet Ω (k + 1) k ξ, β < γ := by
  have hG := starLim_isGreatest L hξ
  constructor
  · intro h β hβ; exact (hG.2 (Or.inr hβ)).trans_lt h
  · intro h
    rcases hG.1 with e | hm
    · rw [e]; exact hγ
    · exact h _ hm

/-- `γ ≤ ξ*ₖ` iff some element of `Pₖ(ξ)` is at least `γ` (`γ > 0`). -/
theorem le_starLim_iff' {k : ℕ} {ξ γ : Ordinal.{0}} (hξ : TLim Ω (k + 1) ξ) (hγ : 0 < γ) :
    γ ≤ starLim Ω k ξ ↔ ∃ β ∈ PSet Ω (k + 1) k ξ, γ ≤ β := by
  have hG := starLim_isGreatest L hξ
  constructor
  · intro h
    rcases hG.1 with e | hm
    · rw [e] at h; exact absurd h (not_le.2 hγ)
    · exact ⟨_, hm, h⟩
  · rintro ⟨β, hβ, h⟩; exact h.trans (hG.2 (Or.inr hβ))

end OneLadder

end LogicUnity.CrossRepo.Wilken2021
