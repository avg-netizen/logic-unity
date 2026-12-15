import LogicUnity.TrackA.UnitRange

/-!
# Evaluation of the unit iteration hierarchy at arbitrary bases

The first iterate is the least epsilon number strictly above its base. From
index two onward, replacing the base by that epsilon number preserves `J`.
These laws supply the ordinal part of total UnitForest normalization in the
existing self-indexed epsilon code algebra.
-/

namespace LogicUnity.CrossRepo.UnitForestJEvaluation

open Ordinal Order LogicUnity.TrackA
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- `J 1 a` is an epsilon number, for every ordinal base `a`. -/
theorem J_one_fixed (a : O) : ω ^ J 1 a = J 1 a := by
  apply le_antisymm
  · rw [J_one, (isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro n
    have h : ω ^ (J 0)^[n] a ≤ (J 0)^[n + 1] a := by
      rw [Function.iterate_succ_apply', J_zero]
      exact le_add_self
    exact h.trans (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] a) (n + 1))
  · exact right_le_opow _ one_lt_omega0

/-- A least-index specification identifies the first iterate without choosing
an ordinal index noncomputably. -/
theorem J_one_eq_eps_of_least {a z : O}
    (least : ∀ y : O, a < ε_ y ↔ z ≤ y) : J 1 a = ε_ z := by
  apply le_antisymm
  · rw [J_one]
    apply Ordinal.iSup_le
    intro n
    have below : ∀ n : ℕ, (J 0)^[n] a < ε_ z := by
      intro n
      induction n with
      | zero => exact (least z).2 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', J_zero]
        exact add_opow_lt_eps ih
    exact (below n).le
  · have mem : J 1 a ∈ Set.range (veblen 1) :=
      (mem_range_veblen one_ne_zero).2 (fun b hb => by
        have h0 : b = 0 := Order.lt_one_iff.1 hb
        subst b
        simpa only [veblen_zero_apply] using J_one_fixed a)
    obtain ⟨y, hy⟩ := mem
    have ay : a < ε_ y := by
      change a < veblen 1 y
      rw [hy]
      exact lt_J 1 a
    exact hy ▸ eps_mono ((least y).1 ay)

/-- From index two onward, `J` forgets the interval between its base and the
least epsilon number strictly above that base. -/
theorem J_ge_two_eq_J_one (a : O) : ∀ l : O, 2 ≤ l → J l a = J l (J 1 a) := by
  intro l
  induction l using Ordinal.limitRecOn with
  | zero =>
    intro h
    exact absurd h (not_le.2 (by norm_num))
  | add_one l ih =>
    intro h
    rw [J_add_one, J_add_one]
    have h1 : 1 ≤ l := by
      have h2 : (2 : O) = 1 + 1 := by norm_num
      rw [h2] at h
      exact Order.lt_add_one_iff.1 (lt_of_lt_of_le (lt_add_one 1) h)
    rcases h1.lt_or_eq with h1 | h1
    · have h2 : (2 : O) ≤ l := by
        have h2 : (2 : O) = 1 + 1 := by norm_num
        rw [h2]
        exact Order.add_one_le_of_lt h1
      have e := ih h2
      have key : ∀ n : ℕ, (J l)^[n + 1] a = (J l)^[n + 1] (J 1 a) := fun n => by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          exact (lt_J 1 a).le.trans
            (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] (J 1 a)) 0)
        | succ n =>
          rw [key n]
          exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] (J 1 a)) (n + 1)
      · apply Ordinal.iSup_le
        intro n
        cases n with
        | zero =>
          have low : J 1 a ≤ (J l)^[1] a := by
            rw [Function.iterate_one, e]
            exact (lt_J l _).le
          exact low.trans (Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) 1)
        | succ n =>
          rw [← key n]
          exact Ordinal.le_iSup (fun n : ℕ => (J l)^[n] a) (n + 1)
    · subst h1
      have key : ∀ n : ℕ, (J 1)^[n] (J 1 a) = (J 1)^[n + 1] a := fun n => by
        rw [Function.iterate_succ_apply]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        refine le_trans ?_ (Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] (J 1 a)) n)
        rw [key n]
        exact J_iter_mono 1 a (Nat.le_succ n)
      · apply Ordinal.iSup_le
        intro n
        rw [key n]
        exact Ordinal.le_iSup (fun n : ℕ => (J 1)^[n] a) (n + 1)
  | limit l hl ih =>
    intro _
    have h2l : (2 : O) < l :=
      lt_of_lt_of_le (natCast_lt_omega0 2) (omega0_le_of_isSuccLimit hl)
    rw [J_limit hl, J_limit hl]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro m
      rcases le_or_gt 2 m.1 with h | h
      · rw [ih m.1 m.2 h]
        exact Ordinal.le_iSup (fun n : Set.Iio l => J n.1 (J 1 a)) m
      · calc J m.1 a ≤ J 2 a := J_mono a h.le
          _ = J 2 (J 1 a) := ih 2 h2l le_rfl
          _ ≤ _ := Ordinal.le_iSup (fun n : Set.Iio l => J n.1 (J 1 a)) ⟨2, h2l⟩
    · apply Ordinal.iSup_le
      intro m
      rcases le_or_gt 2 m.1 with h | h
      · rw [← ih m.1 m.2 h]
        exact Ordinal.le_iSup (fun n : Set.Iio l => J n.1 a) m
      · calc J m.1 (J 1 a) ≤ J 2 (J 1 a) := J_mono _ h.le
          _ = J 2 a := (ih 2 h2l le_rfl).symm
          _ ≤ _ := Ordinal.le_iSup (fun n : Set.Iio l => J n.1 a) ⟨2, h2l⟩

/-- Closed form at any base and every index `1 + b` with `1 ≤ b`. -/
theorem J_add_one_eq_eps_of_least {a z b : O}
    (least : ∀ y : O, a < ε_ y ↔ z ≤ y) (hb : 1 ≤ b) :
    J (1 + b) a = ε_ (z + ω ^ b) := by
  have h2 : (2 : O) ≤ 1 + b := by
    calc (2 : O) = 1 + 1 := by norm_num
      _ ≤ 1 + b := (add_le_add_iff_left _).2 hb
  rw [J_ge_two_eq_J_one a _ h2, J_one_eq_eps_of_least least, J_eps]

end LogicUnity.CrossRepo.UnitForestJEvaluation
