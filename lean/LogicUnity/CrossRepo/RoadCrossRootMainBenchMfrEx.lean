import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrFront

/-!
# The minimal copies change with the ordinal

`exD`: four seeds, one map with 0 ↦ 1, 3 ↦ 3, a second map with 2 ↦ 3. It occurs along ω·2 and along ω². Along ω·2 its least copy is 0, 1, ω, ω+1,
along ω² it is 0, 1, 2, ω (`exD_least`). So the list of the minimal copies depends on the ordinal also where the pattern occurs, and a minimal copy
along a shorter ordinal need not be minimal along a longer one.
-/

namespace LogicUnity.CrossRepo.MainMfr

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
universe u

def exD : Data := (4, [[(0, 1), (3, 3)], [(2, 3)]])

/-- The coefficients of the copy 0, 1, ω, ω+1 and of the copy 0, 1, 2, ω. -/
def exM : List (List ℕ) := [[0, 0, 1, 0], [0, 1, 0, 1]]
def exN : List (List ℕ) := [[0, 0, 0, 1], [0, 1, 1, 0]]

theorem ex_words : (pw exM 0 = [] ∧ pw exM 1 = [0] ∧ pw exM 2 = [0, 1] ∧ pw exM 3 = [0, 1, 0]) ∧
    (pw exN 0 = [] ∧ pw exN 1 = [0] ∧ pw exN 2 = [0, 0] ∧ pw exN 3 = [0, 0, 1]) := by decide

/-- The place 3 is infinite in every copy. -/
theorem exD_inf {α : Ordinal.{u}} {ρ : Fin 4 → Ordinal.{u}} (h : Cop α (rel exD) ρ) : ω ≤ ρ 3 := by
  have k := (h.2.2 ⟨[(0, 1), (3, 3)], by simp [exD]⟩ (0 : Fin 4) (1 : Fin 4) (show (0, 1) ∈ [(0, 1), (3, 3)] by decide)).2.2 (3 : Fin 4) (3 : Fin 4)
    (show (3, 3) ∈ [(0, 1), (3, 3)] by decide) (by decide)
  have l1 : ρ 0 < ρ 1 := h.1 (by decide)
  have l3 : ρ 0 ≤ ρ 3 := h.1.monotone (by decide)
  have k : (ρ 1 - ρ 0) + (ρ 3 - ρ 0) ≤ ρ 3 - ρ 0 := by
    rw [← add_le_add_iff_left (ρ 0), ← add_assoc, Ordinal.add_sub_cancel_of_le l1.le, Ordinal.add_sub_cancel_of_le l3]; exact k
  have p : 1 ≤ ρ 1 - ρ 0 := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun z => absurd l1 (not_lt.mpr (Ordinal.sub_eq_zero_iff_le.mp z)))
  calc ω = 1 * ω := (one_mul _).symm
    _ ≤ (ρ 1 - ρ 0) * ω := mul_le_mul_left p _
    _ ≤ ρ 3 - ρ 0 := Ordinal.add_le_right_iff_mul_omega0_le.mp k
    _ ≤ ρ 3 := Ordinal.sub_le_self _ _

theorem ex_low {ρ : Fin 4 → Ordinal.{u}} (h : StrictMono ρ) : 1 ≤ ρ 1 ∧ 1 + 1 ≤ ρ 2 := by
  have a : 1 ≤ ρ 1 := Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le (h (show (0 : Fin 4) < 1 by decide)))
  refine ⟨a, ?_⟩
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (a.trans_lt (h (show (1 : Fin 4) < 2 by decide)))

/-- The place 2 is infinite in every copy along ω·2. -/
theorem exD_two {ρ : Fin 4 → Ordinal.{u}} (h : Cop (ω * 2) (rel exD) ρ) : ω ≤ ρ 2 := by
  by_contra c
  have c := not_le.mp c
  have k := (h.2.2 ⟨[(2, 3)], by simp [exD]⟩ (2 : Fin 4) (3 : Fin 4) (show (2, 3) ∈ [(2, 3)] by decide)).2.1
  have two : ω * (2 : Ordinal.{u}) = ω + ω := by rw [← one_add_one_eq_two, mul_add, mul_one]
  have e : ρ 2 + ω * 2 = ω * 2 := by rw [two, ← add_assoc, add_omega0 c]
  have e' : ω * 2 - ρ 2 = ω * 2 := by
    conv_lhs => rw [← e]
    exact Ordinal.add_sub_cancel _ _
  rw [e'] at k
  have := (add_le_add_left (exD_inf h) _).trans k
  have := Ordinal.add_le_right_iff_mul_omega0_le.mp this
  have := (mul_le_mul_iff_right₀ omega0_pos).mp this
  exact absurd (natCast_lt_omega0 2) (not_lt.mpr (by exact_mod_cast this))

theorem ex_cop {M : List (List ℕ)} (w : List ℕ) (hf : Fix exD M) (h : ∀ θ ∈ ths exD M, leB θ w = true) :
    Cop.{u} (vl w) (rel exD) fun i : Fin 4 => plg (gp M) i := (cop_iff exD M _).mpr ⟨hf, fun θ hθ => (leB_vl θ w).mp (h θ hθ)⟩

/-- **The least copy along ω·2 is 0, 1, ω, ω+1; along ω² it is 0, 1, 2, ω.** -/
theorem exD_least : IsLeast {ρ : Fin 4 → Ordinal.{u} | Cop (ω * 2) (rel exD) ρ} ![0, 1, ω, ω + 1] ∧
    IsLeast {ρ : Fin 4 → Ordinal.{u} | Cop (ω ^ (2 : Ordinal.{u})) (rel exD) ρ} ![0, 1, 2, ω] := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := ex_words
  have eM : (fun i : Fin 4 => plg (gp.{u} exM) i) = ![0, 1, ω, ω + 1] := by
    funext i
    rw [← vl_pw]
    fin_cases i
    · change vl (pw exM 0) = 0; rw [a0]; rfl
    · change vl (pw exM 1) = 1; rw [a1]; simp [sm]
    · change vl (pw exM 2) = ω; rw [a2]; simp [sm]
    · change vl (pw exM 3) = ω + 1
      rw [a3]
      simp only [sm, Nat.cast_zero, Nat.cast_one, opow_zero, opow_one, add_zero]
      rw [← add_assoc, one_add_omega0]
  have eN : (fun i : Fin 4 => plg (gp.{u} exN) i) = ![0, 1, 2, ω] := by
    funext i
    rw [← vl_pw]
    fin_cases i
    · change vl (pw exN 0) = 0; rw [b0]; rfl
    · change vl (pw exN 1) = 1; rw [b1]; simp [sm]
    · change vl (pw exN 2) = 2; rw [b2]; simp [sm, one_add_one_eq_two]
    · change vl (pw exN 3) = ω; rw [b3]; simp [sm]
  have w1 : vl.{u} [1, 1] = ω * 2 := by
    simp only [sm, Nat.cast_one, opow_one, add_zero]; rw [← one_add_one_eq_two, mul_add, mul_one]
  have w2 : vl.{u} [2] = ω ^ (2 : Ordinal.{u}) := by simp [sm]
  have c1 := ex_cop.{u} (M := exM) [1, 1] (by decide) (by decide)
  have c2 := ex_cop.{u} (M := exN) [2] (by decide) (by decide)
  rw [w1, eM] at c1
  rw [w2, eN] at c2
  refine ⟨⟨c1, fun ρ hρ i => ?_⟩, c2, fun ρ hρ i => ?_⟩
  · have h2 := exD_two hρ
    have h1 := (ex_low hρ.1).1
    have h3 : ω + 1 ≤ ρ 3 := by
      rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (h2.trans_lt (hρ.1 (show (2 : Fin 4) < 3 by decide)))
    fin_cases i
    exacts [zero_le, h1, h2, h3]
  · have h3 := exD_inf hρ
    obtain ⟨h1, h2⟩ := ex_low hρ.1
    rw [one_add_one_eq_two] at h2
    fin_cases i
    exacts [zero_le, h1, h2, h3]

#print axioms exD_least
end LogicUnity.CrossRepo.MainMfr
