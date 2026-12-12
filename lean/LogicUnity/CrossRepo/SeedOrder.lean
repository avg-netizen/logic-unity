import LogicUnity.CrossRepo.SeedHeight

/-!
Order on the literal critical indices. At each precision the projected
period divides the corresponding table size. Raising the precision by one
at most doubles that period, so two inputs can merge only at overflow.
-/

namespace LogicUnity.CrossRepo.Seed.Literal

open Proofs.III25

variable {n : ℕ}

abbrev act (a : Fin (2^n)) := (criticalAction n).act a

theorem inflationary (a : Fin (2^n)) (x : Fin (n+1)) : x ≤ act a x := by
  obtain ⟨i, hi, h⟩ := height_app_threshold a (Nat.le_of_lt_succ x.isLt)
  exact (h (rep x)).mpr (by rw [height_rep]; exact hi)

theorem monotone (a : Fin (2^n)) : Monotone (act a) := by
  intro x y hxy
  obtain ⟨i, _, h⟩ := height_app_threshold a (Nat.le_of_lt_succ (act a x).isLt)
  have hx := (h (rep x)).mp le_rfl
  rw [height_rep] at hx
  exact (h (rep y)).mpr (by rw [height_rep]; exact hx.trans hxy)

/-- The input test for a given output precision uses the literal
first-hit period of the row at that precision. -/
theorem act_iff_period (a : Fin (2^n)) (x : Fin (n+1)) {j : ℕ} (hj : j ≤ n) :
    j ≤ (act a x).val ↔ residueRowPeriod (label a) j ∣ 2^x.val := by
  have p := Nat.two_pow_pos x.val
  have b : 2^x.val ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ x.isLt)
  change j ≤ (height (app a (rep x))).val ↔ _
  rw [height_iff_dvd _ hj, ← label_dvd hj, label_app, rep, label_row p b]
  exact projected_hit (Nat.two_pow_pos j) (Nat.pow_dvd_pow 2 hj) (dyadic_top j)
    (label_pos a) (label_le a) p b (residueRowPeriod_hit _ _)

/-- The predecessor precision can include the top row. In this case
its own period is the whole table size. -/
theorem period_step (r j : ℕ) :
    residueRowPeriod r (j+1) = residueRowPeriod r j ∨
    residueRowPeriod r (j+1) = 2 * residueRowPeriod r j := by
  have big := residueRowPeriod_hit r (j+1)
  have small := residueRowPeriod_hit r j
  have pos := Nat.two_pow_pos j
  have higher := Nat.two_pow_pos (j+1)
  rw [pow_succ'] at big higher
  have lift : PositiveResidue (2^j) (PositiveResidue (2 * 2^j) r) =
      PositiveResidue (2^j) r := by
    unfold PositiveResidue
    rw [Nat.add_sub_cancel, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)]
  rcases (positiveResidue_le higher r).eq_or_lt with top | live
  · rw [top] at big lift
    have eq := (positiveResidue_top_iff pos higher).mpr (Nat.dvd_mul_left _ _)
    rw [← lift, eq] at small
    right
    rw [firstHit_unique big (firstHit_top_row higher),
      firstHit_unique small (firstHit_top_row pos)]
  · rw [← lift] at small
    exact non_top_doubling_period pos (dyadic_top j) (positiveResidue_pos _ _) live big small

/-- Each extra unit of input height buys at least one unit of output
height until the output reaches overflow. -/
theorem order (a : Fin (2^n)) (x y : Fin (n+1)) (h : x < y) :
    act a x < act a y ∨ (act a x).val = n := by
  let j := (act a x).val
  rcases (Nat.le_of_lt_succ (act a x).isLt).eq_or_lt with top | live
  · exact Or.inr top
  left
  have hit := (act_iff_period a x live.le).mp le_rfl
  apply (act_iff_period a y (Nat.succ_le_of_lt live)).mpr
  refine dvd_trans ?_ (Nat.pow_dvd_pow 2 (show x.val+1 ≤ y.val from h))
  rw [pow_succ']
  rcases period_step (label a) j with eq | eq
  · rw [eq]
    exact hit.trans (Nat.dvd_mul_left _ _)
  · rw [eq]
    exact Nat.mul_dvd_mul_left 2 hit

/-- At precision x+1 the projected row is top precisely when x is below
its critical index. Otherwise its period is a proper divisor of 2^(x+1). -/
theorem first_moved (a : Fin (2^n)) (x : Fin (n+1)) (hx : x.val < n) :
    (x < height a → act a x = x) ∧ (height a ≤ x → x < act a x) := by
  have bound : x.val+1 ≤ n := hx
  have mp := Nat.two_pow_pos (x.val+1)
  have top : PositiveResidue (2^(x.val+1)) (label a) = 2^(x.val+1) ↔ x < height a := by
    rw [positiveResidue_top_iff mp (label_pos a), label_dvd bound, ← height_iff_dvd _ bound]
    rfl
  have hit := residueRowPeriod_hit (label a) (x.val+1)
  have moved : x < act a x ↔ residueRowPeriod (label a) (x.val+1) ∣ 2^x.val :=
    act_iff_period a x bound
  constructor
  · intro h
    rw [top.mpr h] at hit
    rw [firstHit_unique hit (firstHit_top_row mp),
      Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at moved
    exact le_antisymm (le_of_not_gt (fun gt => Nat.not_succ_le_self _ (moved.mp gt)))
      (inflationary a x)
  · intro h
    have ap := positiveResidue_pos (2^(x.val+1)) (label a)
    have au := positiveResidue_le mp (label a)
    have live := lt_of_le_of_ne au (mt top.mp (not_lt.mpr h))
    obtain ⟨p, hp, small⟩ := exists_first_hit ap live
    have dvd := (topColumn_iff_periods_dvd _).mp (dyadic_top _) _ _ ap au small
    rw [firstHit_unique hit small] at moved
    apply moved.mpr
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
    have ne : i ≠ x.val+1 := by
      intro e
      rw [e] at hp
      omega
    exact Nat.pow_dvd_pow 2 (by omega)

theorem fixed_iff (a : Fin (2^n)) (x : Fin (n+1)) :
    act a x = x ↔ x < height a ∨ x.val = n := by
  have h := inflationary a x
  rcases (Nat.le_of_lt_succ x.isLt).eq_or_lt with top | live
  · exact ⟨fun _ => Or.inr top, fun _ => by omega⟩
  obtain ⟨fix, move⟩ := first_moved a x live
  omega

end LogicUnity.CrossRepo.Seed.Literal
