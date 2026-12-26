import LogicUnity.CrossRepo.RoadFootAutoLex
import LogicUnity.CrossRepo.RoadFootAutoHydra
import Mathlib.SetTheory.Ordinal.Arithmetic
/-!
# From a certified order to a formula for the rank

`RoadFootCert.rank_eq_of`: if a map r into the ordinals has the certified order and its values form an initial segment, then r is the rank. For values in Cantor normal form
with natural coefficients both conditions are checked place by place (`lex_le`, `lex_init`). Two examples: the rank for `lex2` is ω·x₀ + x₁, the rank for `hydra_low`
is ω·(ω·x₀ + x₁) + x₂ = ω²·x₀ + ω·x₁ + x₂.
-/
namespace LogicUnity.CrossRepo.RoadFootAutoRank
open Ordinal LogicUnity.CrossRepo.RoadFootCert

theorem lex_lt (α β : Ordinal.{0}) (n m : ℕ) : ω * α + n < ω * β + m ↔ α < β ∨ (α = β ∧ n < m) := by
  rcases lt_trichotomy α β with h | rfl | h
  · simp only [h, true_or, iff_true]
    calc ω * α + n < ω * α + ω := by gcongr; exact natCast_lt_omega0 n
      _ = ω * Order.succ α := (mul_succ _ _).symm
      _ ≤ ω * β := by gcongr; exact Order.succ_le_of_lt h
      _ ≤ _ := le_self_add
  · simp
  · simp only [h.not_gt, h.ne', false_and, or_self, iff_false, not_lt]
    refine le_trans ?_ (le_self_add : ω * α ≤ ω * α + n)
    calc ω * β + m ≤ ω * β + ω := by gcongr; exact (natCast_lt_omega0 m).le
      _ = ω * Order.succ β := (mul_succ _ _).symm
      _ ≤ ω * α := by gcongr; exact Order.succ_le_of_lt h
theorem lex_le (α β : Ordinal.{0}) (n m : ℕ) : ω * α + n ≤ ω * β + m ↔ α < β ∨ (α = β ∧ n ≤ m) := by
  rw [← not_lt, lex_lt]
  rcases lt_trichotomy α β with h | rfl | h
  · simp [h, h.not_gt, h.ne']
  · simp
  · simp [h, h.not_gt, h.ne']
theorem lex_init {V : Type} {r : V → Ordinal.{0}} (hr : ∀ v, ∀ a < r v, ∃ w, r w = a) (v : V) (n : ℕ) : ∀ a < ω * r v + n, ∃ w, ∃ m : ℕ, ω * r w + m = a := by
  intro a ha
  obtain ⟨m, hm⟩ := lt_omega0.1 (mod_lt a omega0_ne_zero)
  have e : ω * (a / ω) + m = a := by rw [← hm]; exact div_add_mod a ω
  rw [← e, lex_lt] at ha
  rcases ha with h | ⟨h, -⟩
  · obtain ⟨w, hw⟩ := hr v _ h; exact ⟨w, m, by rw [hw, e]⟩
  · exact ⟨v, m, by rw [← h, e]⟩
theorem nat_init (n : ℕ) : ∀ a < (n : Ordinal.{0}), ∃ m : ℕ, (m : Ordinal.{0}) = a := fun a ha => by
  obtain ⟨m, hm⟩ := lt_omega0.1 (ha.trans (natCast_lt_omega0 n)); exact ⟨m, hm.symm⟩

/-- **lex2**: (a,b) → (a,b−1) or (a−1, anything) has rank ω·a + b. -/
theorem rank_lex2 : ∃ _ : IsWellFounded (Fin 2 → ℕ) (Step RoadFootAutoLex.phi), ∀ x : Fin 2 → ℕ,
    IsWellFounded.rank (Step RoadFootAutoLex.phi) x = ω * (x 0 : Ordinal) + (x 1 : Ordinal) := by
  obtain ⟨i, h⟩ := RoadFootAutoLex.order_iff'
  refine ⟨i, rank_eq_of (fun x y => Iff.rfl) (fun x : Fin 2 → ℕ => ω * (x 0 : Ordinal) + (x 1 : Ordinal)) (fun x y => ?_) fun x a ha => ?_⟩
  · rw [h, lex_le, Nat.cast_lt, Nat.cast_inj]; omega
  · obtain ⟨w, m, hw⟩ := lex_init (r := fun n : ℕ => (n : Ordinal.{0})) nat_init (x 0) (x 1) a ha
    exact ⟨![w, m], by simpa using hw⟩

/-- **hydra_low**: (a,b,c) → (a,b,c−1), (a,b−1,c' ≥ c) or (a−1, b' ≥ b, c) has rank ω·(ω·a + b) + c. -/
theorem rank_hydra : ∃ _ : IsWellFounded (Fin 3 → ℕ) (Step RoadFootAutoHydra.phi), ∀ x : Fin 3 → ℕ,
    IsWellFounded.rank (Step RoadFootAutoHydra.phi) x = ω ^ 2 * (x 0 : Ordinal) + ω * (x 1 : Ordinal) + (x 2 : Ordinal) := by
  obtain ⟨i, h⟩ := RoadFootAutoHydra.order_iff'
  have key : ∀ x : Fin 3 → ℕ, ω ^ 2 * (x 0 : Ordinal.{0}) + ω * (x 1 : Ordinal) + (x 2 : Ordinal) = ω * (ω * (x 0 : Ordinal) + (x 1 : Ordinal)) + (x 2 : Ordinal) := fun x => by
    rw [mul_add, ← mul_assoc, ← pow_two]
  refine ⟨i, fun x => ?_⟩
  rw [key]
  refine rank_eq_of (fun x y => Iff.rfl) (fun x : Fin 3 → ℕ => ω * (ω * (x 0 : Ordinal) + (x 1 : Ordinal)) + (x 2 : Ordinal)) (fun x y => ?_) (fun x a ha => ?_) x
  · have e : ω * (x 0 : Ordinal.{0}) + (x 1 : Ordinal) = ω * (y 0 : Ordinal) + (y 1 : Ordinal) ↔ x 0 = y 0 ∧ x 1 = y 1 := by
      rw [le_antisymm_iff, lex_le, lex_le]; simp only [Nat.cast_lt, Nat.cast_inj]; omega
    rw [h, lex_le, lex_lt, e]; simp only [Nat.cast_lt, Nat.cast_inj]; omega
  · obtain ⟨⟨u, v⟩, m, hw⟩ := lex_init (r := fun p : ℕ × ℕ => ω * (p.1 : Ordinal.{0}) + (p.2 : Ordinal))
      (fun p a ha => by obtain ⟨w, m, h⟩ := lex_init nat_init p.1 p.2 a ha; exact ⟨(w, m), h⟩) (x 0, x 1) (x 2) a ha
    exact ⟨![u, v, m], by simpa using hw⟩

#print axioms rank_lex2
#print axioms rank_hydra
end LogicUnity.CrossRepo.RoadFootAutoRank
