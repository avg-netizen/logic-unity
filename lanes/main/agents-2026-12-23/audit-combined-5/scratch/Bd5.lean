import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysProg
/-! The search bound of `sols` for one variable is at least 100^(2^511) / 10, so it has at least 2^512 decimal digits. -/
open LogicUnity.CrossRepo.OrdSys LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp

theorem bd_ge : ∀ m, 100 ^ (2 ^ m) ≤ 10 * bd 5 (m+1)
  | 0 => by simp [bd]
  | m+1 => by
    have ih := bd_ge m
    have e : bd 5 (m+1+1) = (2 * (5 * bd 5 (m+1)) + 1) * bd 5 (m+1) := rfl
    rw [e, pow_succ 2 m, pow_mul]
    generalize bd 5 (m+1) = b at ih ⊢
    have := Nat.pow_le_pow_left ih 2
    nlinarith

/-- The lengths that `sols` tries for a system with one variable, for example "x = 1" or "x < x". -/
theorem lb_ge (N k : ℕ) (hk : k = 511) : 100 ^ (2 ^ k) ≤ 10 * lb (rb 1) N := by
  have r : rb 1 = 6 := rfl
  have mono : ∀ {a b : ℕ}, a ≤ b → bd 5 a ≤ bd 5 b := fun {a b} h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h1 := bd_ge k
  have h2 : bd 5 (k+1) ≤ vb (6 + N) := mono (by
    rw [hk]
    have : 8 ≤ 6 + N + 2 := by omega
    calc 512 = 8 * (8 * 8) := by norm_num
      _ ≤ _ := Nat.mul_le_mul this (Nat.mul_le_mul this this))
  have p : 1 ≤ pb 6 N := by
    have : 1 ≤ rb (6 + N) := by unfold rb; have : 1 ≤ 6 + N := by omega
                                nlinarith [Nat.zero_le ((6+N)*(6+N)), Nat.zero_le ((6+N)*((6+N)*(6+N)))]
    unfold pb; omega
  have h3 : vb (6 + N) ≤ lb 6 N := Nat.le_mul_of_pos_left _ p
  rw [r]
  exact h1.trans (Nat.mul_le_mul_left _ (h2.trans h3))
#print axioms lb_ge
