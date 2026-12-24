import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysDef

/-!
# Finitely many exponents pressed below ω^(J+1)

`press`: for a finite set E of ordinals and a number J there is a map ψ that is strictly increasing on E, fixes 0, commutes with e ↦ e + ω^j for j ≤ J, never goes up,
and has its values below ω^(J+1). Write e = ω^(J+1)·a + f with f < ω^(J+1). The finitely many a are replaced by their numbers 0, 1, 2, …, and ω^(J+1) by ω^J·N for a
large number N.
-/

namespace LogicUnity.CrossRepo.OrdSys
open Ordinal

universe u

theorem w_pos (j : ℕ) : 0 < (ω : Ordinal.{u}) ^ j := pow_pos omega0_pos j

theorem w_lt {i j : ℕ} (h : i < j) : (ω : Ordinal.{u}) ^ i < ω ^ j := by
  rw [← opow_natCast, ← opow_natCast]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (Nat.cast_lt.mpr h)

theorem w_add {j : ℕ} {a b : Ordinal.{u}} (ha : a < ω ^ j) (hb : b < ω ^ j) : a + b < ω ^ j := by
  rw [← opow_natCast] at *
  exact isPrincipal_add_omega0_opow _ ha hb

/-- An ordinal below ω^(J+1) is below some ω^J·N. -/
theorem w_nat {J : ℕ} {f : Ordinal.{u}} (h : f < ω ^ (J+1)) : ∃ N : ℕ, f < ω ^ J * N := by
  rw [pow_succ] at h
  obtain ⟨c, hc, l⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp h
  obtain ⟨N, rfl⟩ := lt_omega0.mp hc
  exact ⟨N, l⟩

theorem nat_w (J N : ℕ) : (ω : Ordinal.{u}) ^ J * N < ω ^ (J+1) := by
  rw [pow_succ]; exact (mul_lt_mul_iff_right₀ (w_pos J)).mpr (natCast_lt_omega0 N)

/-- The number of elements of A below a. -/
noncomputable def rk (A : Finset Ordinal.{u}) (a : Ordinal.{u}) : ℕ := by classical exact (A.filter (· < a)).card

theorem rk_lt {A : Finset Ordinal.{u}} {a b : Ordinal.{u}} (ha : a ∈ A) (l : a < b) : rk A a < rk A b := by
  classical
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun s => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h1, h2.trans l⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (s (Finset.mem_filter.mpr ⟨ha, l⟩))).2

theorem rk_le (A : Finset Ordinal.{u}) (a : Ordinal.{u}) : (rk A a : Ordinal.{u}) ≤ a := by
  classical
  rcases lt_or_ge a ω with l | l
  · obtain ⟨n, rfl⟩ := lt_omega0.mp l
    refine Nat.cast_le.mpr ?_
    have : (A.filter (· < (n : Ordinal.{u}))) ⊆ (Finset.range n).image (Nat.cast : ℕ → Ordinal.{u}) := fun x hx => by
      have hx := (Finset.mem_filter.mp hx).2
      obtain ⟨m, rfl⟩ := lt_omega0.mp (hx.trans l)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.cast_lt.mp hx), rfl⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (Finset.card_range n).le)
  · exact (natCast_lt_omega0 _).le.trans l

/-- **Pressing finitely many exponents below ω^(J+1).** -/
theorem press (E : Finset Ordinal.{u}) (J : ℕ) : ∃ ψ : Ordinal.{u} → Ordinal.{u}, (∀ e ∈ E, ∀ e' ∈ E, e < e' → ψ e < ψ e') ∧ ψ 0 = 0 ∧
    (∀ e, ∀ j ≤ J, ψ (e + ω ^ j) = ψ e + ω ^ j) ∧ (∀ e, ψ e ≤ e) ∧ ∀ e, ψ e < ω ^ (J+1) := by
  classical
  have p := w_pos.{u} (J+1)
  have md (e : Ordinal.{u}) : e % ω ^ (J+1) < ω ^ (J+1) := Ordinal.mod_lt e p.ne'
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ e ∈ E, e % ω ^ (J+1) < ω ^ J * (N : Ordinal.{u}) := by
    induction E using Finset.induction_on with
    | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert a E _ ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := w_nat (md a)
      have up {n m : ℕ} (l : n ≤ m) : (ω : Ordinal.{u}) ^ J * n ≤ ω ^ J * m := mul_le_mul_right (Nat.cast_le.mpr l) _
      refine ⟨max N M, fun e he => ?_⟩
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hM.trans_le (up (le_max_right _ _))
      · exact (hN e he).trans_le (up (le_max_left _ _))
  let A := E.image (· / ω ^ (J+1))
  let ψ (e : Ordinal.{u}) : Ordinal.{u} := ω ^ J * ((N * rk A (e / ω ^ (J+1)) : ℕ) : Ordinal.{u}) + e % ω ^ (J+1)
  refine ⟨ψ, fun e he e' he' l => ?_, ?_, fun e j hj => ?_, fun e => ?_, fun e => ?_⟩
  · rcases (Ordinal.div_le_left l.le (ω ^ (J+1))).lt_or_eq with c | c
    · have r : rk A (e / ω ^ (J+1)) + 1 ≤ rk A (e' / ω ^ (J+1)) := rk_lt (Finset.mem_image_of_mem _ he) c
      calc ψ e < ω ^ J * ((N * rk A (e / ω ^ (J+1)) : ℕ) : Ordinal.{u}) + ω ^ J * N := (add_lt_add_iff_left _).mpr (hN e he)
        _ = ω ^ J * ((N * (rk A (e / ω ^ (J+1)) + 1) : ℕ) : Ordinal.{u}) := by rw [← mul_add, ← Nat.cast_add, Nat.mul_succ]
        _ ≤ ω ^ J * ((N * rk A (e' / ω ^ (J+1)) : ℕ) : Ordinal.{u}) := mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_le_mul_left N r)) _
        _ ≤ ψ e' := le_self_add
    · change _ + _ < _ + _
      rw [← c]
      refine (add_lt_add_iff_left _).mpr ?_
      have h1 := Ordinal.div_add_mod e (ω ^ (J+1))
      have h2 := Ordinal.div_add_mod e' (ω ^ (J+1))
      rw [← h1, ← h2, ← c] at l
      have := (add_lt_add_iff_left _).mp l
      simpa using this
  · have : rk A 0 = 0 := by
      have : (A.filter (· < (0 : Ordinal.{u}))) = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ h => absurd h not_lt_zero
      unfold rk; rw [this]; rfl
    simp only [ψ, Ordinal.zero_div, this, Nat.mul_zero, Nat.cast_zero, mul_zero, Ordinal.zero_mod, add_zero]
  · have s : e % ω ^ (J+1) + ω ^ j < ω ^ (J+1) := w_add (md e) (w_lt (Nat.lt_succ_of_le hj))
    have e1 : e + ω ^ j = ω ^ (J+1) * (e / ω ^ (J+1)) + (e % ω ^ (J+1) + ω ^ j) := by rw [← add_assoc, Ordinal.div_add_mod]
    have d : (e + ω ^ j) / ω ^ (J+1) = e / ω ^ (J+1) := by rw [e1, Ordinal.mul_add_div _ p.ne', Ordinal.div_eq_zero_of_lt s, add_zero]
    have m : (e + ω ^ j) % ω ^ (J+1) = e % ω ^ (J+1) + ω ^ j := by rw [e1, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt s]
    simp only [ψ, d, m, add_assoc]
  · conv_rhs => rw [← Ordinal.div_add_mod e (ω ^ (J+1))]
    refine add_le_add ?_ le_rfl
    generalize e / ω ^ (J+1) = q
    rw [pow_succ, mul_assoc, Ordinal.natCast_mul]
    refine mul_le_mul_right ?_ _
    exact (mul_le_mul_left (natCast_lt_omega0 N).le _).trans (mul_le_mul_right (rk_le _ _) _)
  · exact w_add (nat_w J _) (md e)

end LogicUnity.CrossRepo.OrdSys
