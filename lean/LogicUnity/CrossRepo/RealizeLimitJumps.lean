import LogicUnity.CrossRepo.RealizeLimitCritical

/-!
# The first extra bit of a negative address

If the row at level n is −2^k, the lift with unchanged numeric
address hits the old top at column 2^k. Thus the lift's period
doubles. This uniquely determines every idempotent projection.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical

theorem numeral_at {a n : ℕ} (p : 0 < a) (b : a ≤ 2^n) :
    (word (shiftWord (a-1))).val n = a := by
  change evalL n (shiftWord _) = _
  rw [shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p b]

theorem inner_period {n k a z : ℕ} (az : a < z) (zn : z < 2^n)
    (h : a + 2^k = 2^n) {p : ℕ} (e : FirstHit (2^(n+1)) z p) :
    p ∣ a := by
  let y := word (shiftWord (z-1))
  have hy : y.val n = z := numeral_at (by omega) zn.le
  have gy : y.val (n+1) = z := numeral_at (by omega) (by rw [pow_succ];omega)
  have b := period_bound y (n:=n) (by omega)
  have s : width y n < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have v := hit y (n+1)
  rw [gy] at v
  rw [firstHit_unique e v]
  have t : k ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have d : 2^k ∣ a + 2^k := h.symm ▸ pow_dvd_pow 2 t
  exact (pow_dvd_pow 2 ((width_succ y n).trans s)).trans
    ((Nat.dvd_add_iff_left (dvd_refl _)).mpr d)

theorem lower_half_run {n k a : ℕ} (ap : 0 < a) (h : a + 2^k = 2^n)
    {i : ℕ} (ip : 0 < i) (ib : i ≤ 2^k) :
    value (2^(n+1)) a i = a+i := by
  have an : a < 2^(n+1) := by rw [pow_succ];omega
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases g : i = 0
    · subst i
      exact (value_source _).first ap an
    have b : i < 2^(n+1) := by rw [pow_succ];omega
    rw [(value_source _).next ap an (by omega) b,ih (by omega) (by omega)]
    have zn : a+i < 2^(n+1) := by rw [pow_succ];omega
    obtain ⟨p,_,e⟩ := exists_first_hit (show 0 < a+i by omega) zn
    have d := inner_period (show a < a+i by omega) (by omega : a+i < 2^n) h e
    exact (hits_first_iff_dvd (by omega) zn e (by omega) (by omega)).mpr
      (by simpa only [Nat.add_sub_cancel] using d)

theorem lower_half_jump {x : Point} {n k : ℕ} (h : x.val (n+1) + 2^k = 2^n) :
    k < width x (n+1) := by
  by_contra! b
  have e := (hit x (n+1)).2.2.1
  rw [lower_half_run (range _ _).1 h (Nat.two_pow_pos _) (Nat.pow_le_pow_right (by decide) b),
      pow_succ] at e
  have := Nat.pow_le_pow_right (by decide : 0 < 2) b
  have := Nat.two_pow_pos n
  omega

variable {x : Point} {k n : ℕ}

/-- The critical period occurs exactly at the last possible address
of that critical level, including in a finite table. -/
theorem At.last (h : At x k) (l : k < n) :
    width x n = k ↔ x.val n + 2^k = 2^n := by
  have u : k ≤ width x n := by simpa [min_eq_right l.le] using h.width_lower n
  constructor
  · intro e
    induction n, l using Nat.le_induction with
    | base => rw [h.first,pow_succ];omega
    | succ n l ih =>
      have a : k ≤ width x n := by
        simpa [min_eq_right (show k ≤ n by omega)] using h.width_lower n
      have v := ih a (le_antisymm ((width_mono x (Nat.le_succ n)).trans_eq e) a)
      rcases lifts x n with b|b
      · have := lower_half_jump (x:=x) (n:=n) (k:=k) (by omega)
        omega
      · rw [pow_succ];omega
  · intro e
    have a := period_bound x (mt (h n).mp l.not_ge)
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)) u

theorem At.jump (h : At x k) (l : k < n) (e : x.val n + 2^k = 2^n)
    (g : x.val (n+1) = x.val n) : width x (n+1) = k+1 := by
  have a := lower_half_jump (x:=x) (n:=n) (k:=k) (by omega)
  have b := width_succ x n
  rw [(h.last l).mpr e] at b
  omega

theorem finite_unique {y : Point} (a : At x k) (b : At y k) (i : Idem x) (j : Idem y) :
    x = y := by
  apply ext
  intro m
  rcases le_or_gt m k with l|l
  · rw [(a m).mpr l,(b m).mpr l]
  · have ex := (a.last l).mp ((a.idem_index.mp i m).trans (min_eq_right l.le))
    have ey := (b.last l).mp ((b.idem_index.mp j m).trans (min_eq_right l.le))
    omega

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.lower_half_run
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.last
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.jump
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.finite_unique
