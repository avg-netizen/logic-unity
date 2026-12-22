import LogicUnity.CrossRepo.RealizeTapePointwiseOrigin

/-!
# Gaps grow through every chart, including skipped source addresses

Each gap pays for the entire interval from the first entry to
its left endpoint. Once a dyadic boundary above the initial point
has been crossed, the same triple condition holds from zero.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}
variable {m n : ℕ}

theorem gaps_grow (a : Admitted P xs) (h : i < j) (d : j < k) (v : k < xs.length) :
    read xs j - read xs i ≤ read xs k - read xs j := by
  have l := (Nat.zero_le _).trans_lt h
  have t : read xs 0 ≤ read xs i := by
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact le_rfl
    exact (read_lt a.sorted p (by omega)).le
  have w := origin_gap a l d v
  omega

theorem gaps_strict (a : Admitted P xs) (p : 0 < i) (h : i < j) (d : j < k)
    (v : k < xs.length) :
    read xs j - read xs i < read xs k - read xs j := by
  have t := read_lt a.sorted p (by omega)
  have g := read_lt a.sorted h (by omega)
  have w := origin_gap a (p.trans h) d v
  omega

theorem factor (a : Admitted P xs) (p : 0 < i) (t : i+n < xs.length) :
    2^n*(read xs i-read xs 0) ≤ read xs (i+n)-read xs 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_right_comm,Nat.add_succ]
    have b := origin_gap a (show 0 < i+n by omega) (Nat.lt_succ_self _) t
    have c := ih (by omega)
    omega

theorem minimum_position (a : Admitted P xs) (t : n+1 < xs.length) :
    read xs 0 + 2^n ≤ read xs (n+1) := by
  have j := factor (i:=1) (n:=n) a (by decide) (by omega)
  have e := read_lt a.sorted (show 0 < 1 by decide) (by omega)
  have w := Nat.mul_le_mul_left (2^n) (show 1 ≤ read xs 1 - read xs 0 by omega)
  rw [Nat.mul_one] at w
  rw [Nat.add_comm 1 n] at j
  have u := Nat.two_pow_pos n
  omega

theorem initial_zero_triple (a : Admitted P xs) (c : read xs 0 < 2^n)
    (b : 2^n ≤ read xs i) (d : i < j) (v : j < xs.length) :
    Triple 0 (read xs i) (read xs j) := by
  have t : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;omega)
  exact (origin a t d v).back_interval (dvd_zero (2^n)) (Nat.zero_le _)
    (by simpa using c) (by simpa using b) (read_lt a.sorted d v)

theorem doubles_after (a : Admitted P xs) (c : read xs 0 < 2^n)
    (b : 2^n ≤ read xs i) (d : i < j) (v : j < xs.length) :
    2*read xs i ≤ read xs j := by
  simpa only [Nat.zero_add] using
    RealizeTapeGaps.triple ((Nat.zero_le _).trans_lt (c.trans_le b)) (initial_zero_triple a c b d v)

/-- This excludes the additive reversal with a skipped predecessor
even if the initial label is positive and the endpoints are unaligned. -/
theorem no_additive (a : Admitted P xs) (c : read xs 0 < 2^n)
    (b : 2^n ≤ read xs i) (u : i < j) (d : j < k) (v : k < xs.length) :
    read xs j + read xs i < read xs k := by
  have h := read_lt a.sorted u (by omega)
  have w := doubles_after a c (b.trans h.le) d v
  omega

theorem zero_gap (a : Admitted P xs) (z : read xs 0 = 0)
    (p : 0 < i) (d : i < j) (v : j < xs.length) :
    2*read xs i ≤ read xs j := by
  simpa only [z,Nat.zero_add] using origin_gap a p d v

theorem strict_overshoot (a : Admitted P xs) (z : read xs 0 = 0)
    (l : read xs i < 2^(p+n)) (b : 2^(p+n) < 2*read xs i)
    (r : Returns (2^(p+n)) (2^p)) (d : i < j) (v : j < xs.length) :
    2^(p+n+n) < read xs j := by
  have c : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;omega)
  have t := origin a c d v
  rw [z] at t
  exact t.over (read_lt a.sorted d v) r l b

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.gaps_grow
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.minimum_position
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.initial_zero_triple
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.no_additive
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.strict_overshoot
