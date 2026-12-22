import LogicUnity.CrossRepo.RealizeTapePointwiseOriginBounds
import LogicUnity.CrossRepo.RealizeTapePointwiseDiagonal

/-!
# Faster growth from a positive initial point

A positive origin c cannot be divisible by the least power of
two greater than c. Hence once x has reached 2c every further
triple at c at least triples the distance to the origin.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}
variable {c x y n : ℕ}

theorem Triple.far (h : Triple c x y) (p : 0 < c) (d : 2*c ≤ x) (u : x < y) :
    3*x ≤ 2*c+y := by
  by_contra! l
  have a := Nat.log2_self_le p.ne'
  have b := h.aligned (n:=c.log2) u l (by omega)
  exact (Nat.lt_log2_self (n:=c)).not_ge (Nat.le_of_dvd p b)

theorem growth_from_positive (a : Admitted P xs) (p : 0 < read xs 0)
    (l : 2 * read xs 0 ≤ read xs i) (d : i < j) (v : j < xs.length) :
    3*read xs i ≤ 2*read xs 0+read xs j := by
  have g : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;omega)
  exact (origin a g d v).far p l (read_lt a.sorted d v)

theorem triple_factor (a : Admitted P xs) (p : 0 < read xs 0)
    (l : 2 * read xs 0 ≤ read xs i) (v : i+n < xs.length) :
    3^n * (read xs i-read xs 0) ≤ read xs (i+n)-read xs 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have t : read xs i ≤ read xs (i+n) := by
      rcases (show i ≤ i+n by omega).eq_or_lt with u|u
      · exact le_of_eq (congrArg (read xs) u)
      exact (read_lt a.sorted u (by omega)).le
    have g := growth_from_positive a p (l.trans t) (Nat.lt_succ_self _) v
    have w := ih (by omega)
    rw [pow_succ,mul_right_comm,Nat.add_succ]
    omega

theorem absolute_factor (a : Admitted P xs) (d : 0 < i)
    (l : 2 * read xs 0 ≤ read xs i) (v : i+n < xs.length) :
    2^n * read xs i ≤ read xs (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := ih (by omega)
    have y : read xs i ≤ read xs (i+n) := by
      exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans e
    have g : 2*read xs (i+n) ≤ read xs (i+n).succ := by
      rcases Nat.eq_zero_or_pos (read xs 0) with c|c
      · exact zero_gap a c (by omega) (by omega) v
      have w := growth_from_positive a c (l.trans y) (Nat.lt_succ_self _) v
      omega
    rw [pow_succ,mul_right_comm,Nat.add_succ]
    omega

theorem absolute_strict (a : Admitted P xs) (p : 0 < read xs 0)
    (l : 2 * read xs 0 ≤ read xs i) (t : 2 ≤ n) (v : i+n < xs.length) :
    2^n * read xs i + 2 ≤ read xs (i+n) := by
  have d : 0 < i := Nat.pos_of_ne_zero (by rintro rfl;omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have w := absolute_factor (n:=r) a d l (by omega)
  have k := Nat.mul_le_mul_right (read xs i)
    (pow_le (show 1 ≤ r by omega))
  rw [pow_one] at k
  have g := growth_from_positive a p (show 2*read xs 0 ≤ read xs (i+r) by omega)
    (Nat.lt_succ_self _) v
  rw [pow_succ,mul_right_comm,Nat.add_succ i r]
  omega

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.triple_factor
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.absolute_factor
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.absolute_strict
