import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrEx

/-! Second reader's check for `movers-front`: the example `exD` along ω, and a pattern of my own along ω, ω·2 and ω². -/

namespace AuditFront

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMfr
open LogicUnity.CrossRepo.MainMeasSum (sm)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
universe u

theorem two_mul' : ω * (2 : Ordinal.{u}) = ω + ω := by rw [← one_add_one_eq_two, mul_add, mul_one]

/-- `exD` has no copy along ω. -/
theorem exD_omega (ρ : Fin 4 → Ordinal.{u}) : ¬ Cop ω (rel exD) ρ := fun h => absurd (h.2.1 (3 : Fin 4)) (not_lt.mpr (exD_inf h))

/-- Three seeds: one map with 0 ↦ 1, 2 ↦ 2, a second map with 1 ↦ 2. -/
def E : Data := (3, [[(0, 1), (2, 2)], [(1, 2)]])

/-- What the two maps say. -/
theorem E_iff {α : Ordinal.{u}} {ρ : Fin 3 → Ordinal.{u}} (h : Cop α (rel E) ρ) :
    ρ 0 + (ρ 1 - ρ 0) * ω ≤ ρ 2 ∧ ρ 1 + (ρ 2 - ρ 1) * ω ≤ α := by
  have l1 : ρ 0 ≤ ρ 1 := h.1.monotone (by decide)
  have l2 : ρ 0 ≤ ρ 2 := h.1.monotone (by decide)
  have l3 : ρ 1 ≤ ρ 2 := h.1.monotone (by decide)
  have k := (h.2.2 ⟨[(0, 1), (2, 2)], by simp [E]⟩ (0 : Fin 3) (1 : Fin 3) (show (0, 1) ∈ [(0, 1), (2, 2)] by decide)).2.2 (2 : Fin 3) (2 : Fin 3)
    (show (2, 2) ∈ [(0, 1), (2, 2)] by decide) (by decide)
  have m := (h.2.2 ⟨[(1, 2)], by simp [E]⟩ (1 : Fin 3) (2 : Fin 3) (show (1, 2) ∈ [(1, 2)] by decide)).2.1
  have k' : (ρ 1 - ρ 0) + (ρ 2 - ρ 0) ≤ ρ 2 - ρ 0 := by
    rw [← add_le_add_iff_left (ρ 0), ← add_assoc, Ordinal.add_sub_cancel_of_le l1, Ordinal.add_sub_cancel_of_le l2]; exact k
  have m' : (ρ 2 - ρ 1) + (α - ρ 1) ≤ α - ρ 1 := by
    rw [← add_le_add_iff_left (ρ 1), ← add_assoc, Ordinal.add_sub_cancel_of_le l3, Ordinal.add_sub_cancel_of_le (h.2.1 (1 : Fin 3)).le]; exact m
  constructor
  · conv_rhs => rw [← Ordinal.add_sub_cancel_of_le l2]
    exact (add_le_add_iff_left _).mpr (Ordinal.add_le_right_iff_mul_omega0_le.mp k')
  · conv_rhs => rw [← Ordinal.add_sub_cancel_of_le (h.2.1 (1 : Fin 3)).le]
    exact (add_le_add_iff_left _).mpr (Ordinal.add_le_right_iff_mul_omega0_le.mp m')

theorem pos_sub {a b : Ordinal.{u}} (l : a < b) : ω ≤ (b - a) * ω := by
  have p : 1 ≤ b - a := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun z => absurd l (not_lt.mpr (Ordinal.sub_eq_zero_iff_le.mp z)))
  calc ω = 1 * ω := (one_mul _).symm
    _ ≤ (b - a) * ω := mul_le_mul_left p _

theorem E_inf {α : Ordinal.{u}} {ρ : Fin 3 → Ordinal.{u}} (h : Cop α (rel E) ρ) : ρ 0 + ω ≤ ρ 2 :=
  ((add_le_add_iff_left _).mpr (pos_sub (h.1 (show (0 : Fin 3) < 1 by decide)))).trans (E_iff h).1

theorem E_omega (ρ : Fin 3 → Ordinal.{u}) : ¬ Cop ω (rel E) ρ := fun h =>
  absurd (h.2.1 (2 : Fin 3)) (not_lt.mpr (le_add_self.trans (E_inf h)))

theorem sub_big {a b : Ordinal.{u}} (ha : a < ω) (hb : ω ≤ b) : ω ≤ b - a := by
  rw [← add_le_add_iff_left a, Ordinal.add_sub_cancel_of_le (ha.le.trans hb), add_omega0 ha]; exact hb

theorem sq_big : ω * (2 : Ordinal.{u}) < ω * ω := (mul_lt_mul_iff_right₀ omega0_pos).mpr (by exact_mod_cast natCast_lt_omega0 2)

theorem E_two (ρ : Fin 3 → Ordinal.{u}) : ¬ Cop (ω * 2) (rel E) ρ := by
  intro h
  obtain ⟨k, m⟩ := E_iff h
  have l2 := h.2.1 (2 : Fin 3)
  have i := E_inf h
  rcases lt_or_ge (ρ 0) ω with a | a
  · rcases lt_or_ge (ρ 1) ω with b | b
    · have c := sub_big b (le_add_self.trans i)
      exact absurd ((mul_le_mul_left c ω).trans (le_add_self.trans m)) (not_le.mpr sq_big)
    · have c := sub_big a b
      exact absurd (((mul_le_mul_left c ω).trans (le_add_self.trans k)).trans l2.le) (not_le.mpr sq_big)
  · have : ω + ω ≤ ρ 2 := (add_le_add_left a ω).trans i
    rw [← two_mul'] at this
    exact absurd l2 (not_lt.mpr this)

/-- The coefficients of 0, 1, ω. -/
def EM : List (List ℕ) := [[0, 0, 1], [0, 1, 0]]

theorem E_sq : IsLeast {ρ : Fin 3 → Ordinal.{u} | Cop (ω ^ (2 : Ordinal.{u})) (rel E) ρ} ![0, 1, ω] := by
  have e : (fun i : Fin 3 => plg (gp.{u} EM) i) = ![0, 1, ω] := by
    have a : pw EM 0 = [] ∧ pw EM 1 = [0] ∧ pw EM 2 = [0, 1] := by decide
    funext i
    rw [← vl_pw]
    fin_cases i
    · change vl (pw EM 0) = 0; rw [a.1]; rfl
    · change vl (pw EM 1) = 1; rw [a.2.1]; simp [sm]
    · change vl (pw EM 2) = ω; rw [a.2.2]; simp [sm]
  have hf : Fix E EM := by decide
  have ht : ∀ θ ∈ ths E EM, leB θ [2] = true := by decide
  have c : Cop.{u} (vl [2]) (rel E) fun i : Fin 3 => plg (gp EM) i := (cop_iff E EM _).mpr ⟨hf, fun θ hθ => (leB_vl θ [2]).mp (ht θ hθ)⟩
  rw [e, show vl.{u} [2] = ω ^ (2 : Ordinal.{u}) by simp [sm]] at c
  refine ⟨c, fun ρ hρ i => ?_⟩
  have h1 : 1 ≤ ρ 1 := Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le (hρ.1 (show (0 : Fin 3) < 1 by decide)))
  have h2 : ω ≤ ρ 2 := le_add_self.trans (E_inf hρ)
  fin_cases i
  exacts [zero_le, h1, h2]

/-- The place 2 of the least copy of `exD` against the place 3 of the least copy 0, 1, 2, 3 of four seeds without maps:
the comparison depends on the ordinal, so `Agree` fails for the two worlds ω·2 and ω². -/
theorem not_same {a b : Fin 4 → Ordinal.{u}} (ha : IsLeast {ρ | Cop (ω * 2) (rel exD) ρ} a)
    (hb : IsLeast {ρ | Cop (ω ^ (2 : Ordinal.{u})) (rel exD) ρ} b) : ¬ a 2 ≤ 3 ∧ b 2 ≤ 3 := by
  rw [ha.unique exD_least.1, hb.unique exD_least.2]
  constructor
  · change ¬ ω ≤ (3 : Ordinal.{u})
    exact not_le.mpr (by exact_mod_cast natCast_lt_omega0 3)
  · change (2 : Ordinal.{u}) ≤ 3
    exact_mod_cast (by norm_num : (2 : ℕ) ≤ 3)

#print axioms exD_omega
#print axioms E_omega
#print axioms E_two
#print axioms E_sq
#print axioms not_same
end AuditFront
