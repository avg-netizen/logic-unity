import LogicUnity.CrossRepo.RealizeTapePointwiseOriginLog

/-!
# A sharp bound on the intermediate entries of a positive chart

At a bound with geometric increments on the log scale, a unit
excess at an earlier entry gets multiplied by every remaining
factor. This detects equality through the penultimate position.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppFiniteCriticalAction RawBLPWellFormed RawOrderedCopy RawStableCopy
open RealizeFiniteOrbits RealizeTapeRecognition
open RealizeRowSolver (witness)

variable {P : Pat} {xs : List ℕ} {i j k p q : ℕ} {r : Row × ℕ}
variable {c x y n b t m : ℕ}

/-- The multiplier from step i to step j for an initial log gap t. -/
def multiplier (t i j : ℕ) := 2^(t*2^j - t*2^i)

theorem mul_join (t : ℕ) (p : i ≤ j) (q : j ≤ k) :
    multiplier t j k * multiplier t i j = multiplier t i k := by
  have u := Nat.mul_le_mul_left t (pow_le p)
  have v := Nat.mul_le_mul_left t (pow_le q)
  unfold multiplier
  rw [←pow_add,show t*2^k-t*2^j+(t*2^j-t*2^i) = t*2^k-t*2^i by omega]

theorem mul_step (t i : ℕ) : multiplier t i (i+1) = 2^(t*2^i) := by
  unfold multiplier
  rw [pow_succ _ i,←Nat.mul_assoc,Nat.mul_two,Nat.add_sub_cancel]

theorem mul_last (t : ℕ) (h : m < n) : 2^(t*2^(n-1)) ≤ multiplier t m n := by
  have p := Nat.mul_le_mul_left t (pow_le (by omega : m ≤ n-1))
  rw [←mul_step t (n-1),Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact pow_le (by omega)

variable (a : Admitted P xs) (l : 2^b ≤ read xs 0) (u : read xs 0 < 2^(b+1))
    (d : 0 < i) (w : 2^(b+t) ≤ read xs i)

include a l u d w in
theorem ratio_window (h : m ≤ n) (v : i+n < xs.length) :
    multiplier t m n * read xs (i+m) ≤ read xs (i+n) := by
  induction n,h using Nat.le_induction with
  | base => simp [multiplier]
  | succ n h ih =>
    have y := origin a (show 0 < i+n by omega) (Nat.lt_succ_self _) v
    have r := y.ratio (read_lt a.sorted (by omega) (by omega))
      (read_lt a.sorted (Nat.lt_succ_self _) v) l u
      (price_factor (n:=n) a l u d w (by omega))
    rw [←mul_join t h (Nat.le_succ n),mul_step,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans r

include a l u d w in
theorem ratio_from (v : i+n < xs.length) :
    multiplier t 0 n * read xs i ≤ read xs (i+n) := ratio_window a l u d w (Nat.zero_le n) v

include a l u d w in
theorem ratio_exact (v : i+n < xs.length)
    (r : read xs (i+n) < multiplier t 0 n * read xs i + 2^(t*2^(n-1))) (h : m < n) :
    read xs (i+m) = multiplier t 0 m * read xs i := by
  have y := ratio_from (n:=m) a l u d w (by omega)
  symm
  apply y.eq_or_lt.resolve_right
  intro f
  have k := Nat.mul_le_mul_left (multiplier t m n) (Nat.succ_le_of_lt f)
  rw [Nat.mul_succ,←Nat.mul_assoc,mul_join t (Nat.zero_le _) h.le] at k
  exact r.not_ge (le_trans (Nat.add_le_add_left (mul_last t h) _)
    (k.trans (ratio_window a l u d w h.le v)))

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.ratio_window
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.ratio_exact
