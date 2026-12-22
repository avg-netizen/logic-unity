import LogicUnity.CrossRepo.RealizeTapePointwiseOriginGrowth

/-!
# The common-origin inequality repeats on binary exponents

For positive c and a triple c ↦ x ↦ y, each full dyadic step
between the levels of c and x costs at least one between x and y.
None of the three values need themselves be powers of two.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k u v p q : ℕ} {r : Row × ℕ}
variable {c x y n b t : ℕ}

theorem Triple.ratio (h : Triple c x y) (a : c < x) (v : x < y)
    (l : 2^b ≤ c) (u : c < 2^(b+1)) (w : 2^(b+n) ≤ x) :
    2^n*x ≤ y := by
  rcases Nat.eq_zero_or_pos n with rfl|e
  · simpa using v.le
  have r : Triple (2^b) x y := by
    have s := (pow_le (Nat.add_le_add_left e b)).trans w
    rw [pow_succ,Nat.mul_two] at u s
    exact h.back_interval (dvd_refl _) l u s v
  have z := Nat.lt_succ_self y
  obtain ⟨f,k,j,d⟩ := (triple_iff (l.trans_lt (a.trans (v.trans z))) (v.trans z) z).mp r
  have m := growth (actN_fix ((Nat.two_pow_pos _).trans_eq k.symm))
    ((actN_mono _ _ w).trans_lt (d.trans_lt z))
  rw [j] at m
  exact m.trans ((actN_mono _ _ w).trans_eq d)

theorem log_power (d : 2^n ≤ x) : n ≤ x.log2 := by
  have g : n < x.log2+1 := exp_lt (d.trans_lt Nat.lt_log2_self)
  omega

theorem Triple.log_gap (h : Triple c x y) (p : 0 < c) (a : c < x) (v : x < y) :
    2*x.log2 ≤ c.log2+y.log2 := by
  have r := Nat.log2_self_le p.ne'
  have s := Nat.log2_self_le (p.trans a).ne'
  have m := log_power (r.trans a.le)
  have w : 2^(x.log2-c.log2)*x ≤ y :=
    h.ratio a v r Nat.lt_log2_self (by rw [Nat.add_sub_of_le m];exact s)
  have q := (Nat.mul_le_mul_left _ s).trans w
  rw [←pow_add] at q
  have b := log_power q
  omega

theorem chart_logs (a : Admitted P xs) (p : 0 < read xs 0)
    (d : 0 < i) (l : i < j) (u : j < xs.length) :
    2*(read xs i).log2 ≤ (read xs 0).log2+(read xs j).log2 :=
  (origin a d l u).log_gap p (read_lt a.sorted d (by omega)) (read_lt a.sorted l u)

theorem log_factor (a : Admitted P xs) (p : 0 < read xs 0)
    (d : 0 < i) (t : i+n < xs.length) :
    2^n*((read xs i).log2-(read xs 0).log2) ≤
      (read xs (i+n)).log2-(read xs 0).log2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_right_comm,Nat.add_succ]
    have b := chart_logs a p (show 0 < i+n by omega) (Nat.lt_succ_self _) t
    have c := ih (by omega)
    omega

theorem price_factor (a : Admitted P xs) (l : 2^b ≤ read xs 0)
    (u : read xs 0 < 2^(b+1)) (d : 0 < i) (w : 2^(b+t) ≤ read xs i)
    (v : i+n < xs.length) :
    2^(b+t*2^n) ≤ read xs (i+n) := by
  induction n with
  | zero => simpa using w
  | succ n ih =>
    have q := ih (by omega)
    have k := origin a (show 0 < i+n by omega) (Nat.lt_succ_self _) v
    have r := k.ratio (read_lt a.sorted (by omega) (by omega))
      (read_lt a.sorted (Nat.lt_succ_self _) v) l u q
    have z := (Nat.mul_le_mul_left _ q).trans r
    rw [←pow_add] at z
    rw [pow_succ _ n,←Nat.mul_assoc,Nat.mul_two,show b+(t*2^n+t*2^n) =
      t*2^n+(b+t*2^n) by omega,Nat.add_succ]
    exact z

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.log_gap
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.log_factor
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.price_factor
