import LogicUnity.CrossRepo.RealizeCompletionForce

/-!
# The only two possible small starts under the cap

If the start is below D², both later entries and the start are
forced. At D² the final triple also has sharp bounds for k positive.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart
open RealizeTapePointwise
open AppDyadicCritical (Leveled)

namespace Force

variable {P : Pat} {xs ys : List ℕ} {p x y k n : ℕ}

theorem small (h : Triple p x y) (v : x < y) (u : 2 ≤ p)
    (w : tower k * p ≤ x) (b : y ≤ tower (k+2)) (e : p < tower (k+1)) :
    p = tower k ∧ x = tower (k+1) ∧ y = tower (k+2) := by
  have m := lower h v u w b
  have t : tower (k+1) ≤ x := by
    rw [tower_succ]
    exact (Nat.mul_le_mul_left _ m).trans w
  let a := p.log2
  have l : 2^a ≤ p := Nat.log2_self_le (by omega)
  have g : p < 2^(a+1) := Nat.lt_log2_self
  have z : a < 2^(k+1) := exp_lt (l.trans_lt e)
  have i : 2^a + 2^a ≤ x :=
    (show 2^a + 2^a ≤ p+p by omega).trans (by
      rw [←Nat.two_mul]
      exact (Nat.mul_le_mul_right p (returns_tower k).lt).trans w)
  rw [pow_succ,Nat.mul_two] at g
  have j := h.back_interval (dvd_refl _) l g i v
  have c := j.back_exp (dvd_zero (2^(k+1))) (Nat.zero_le _) (by omega)
    (by rw [Nat.zero_add];exact t) v
  have d : 2^(0+2^k+1) ≤ x := by
    rw [Nat.zero_add,pow_succ _ (2^k),Nat.mul_comm]
    exact (tower_double k).trans t
  obtain ⟨r,s⟩ := c.power_price v d
  rw [Nat.zero_add] at r s
  have eq : y = tower (k+2) := le_antisymm b r
  have xx : x = tower (k+1) := by simpa only [tower,Nat.zero_add] using s eq
  rw [xx,tower_succ] at w
  exact ⟨le_antisymm (Nat.le_of_mul_le_mul_left w (Nat.two_pow_pos _)) m,xx,eq⟩

theorem two_starts (h : Triple p x y) (v : x < y) (u : 2 ≤ p)
    (w : tower k * p ≤ x) (b : y ≤ tower (k+2)) (d : p ≤ tower (k+1)) :
    p = tower (k+1) ∨ (p = tower k ∧ x = tower (k+1) ∧ y = tower (k+2)) :=
  d.eq_or_lt.imp_right (small h v u w b)

theorem large (h : Triple (tower (k+1)) x y) (v : x < y) (a : 0 < k)
    (w : tower k * tower (k+1) ≤ x) (b : y ≤ tower (k+2)) :
    x = 2^(2^(k+1)+2^k) ∧ y = tower (k+2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have t : 2^(2^(n+1+1)+2^n+1) ≤ x := by
    apply le_trans _ w
    unfold tower
    rw [Nat.mul_comm,←pow_add]
    exact pow_le (by rw [pow_succ 2 n];have := Nat.two_pow_pos n;omega)
  obtain ⟨r,s⟩ := h.power_price v t
  have d : 2^(n+1+1)+2^(n+2) = 2^(n+1+2) := by
    exact (Nat.mul_two (2^(n+2))).symm.trans (pow_succ _ (n+2)).symm
  rw [d] at r s
  have e : y = tower (n+1+2) := le_antisymm b r
  exact ⟨s e,e⟩

/-- One decidable triple test. No evaluation of the test is required. -/
def short (k : ℕ) := RealizeRowSolver.witness
  [tower k,tower (k+1),tower (k+2)] 1 |>.isSome

def start (k : ℕ) := if short k then tower k else tower (k+1)

theorem start_spec (k : ℕ) :
    start k = tower k ↔ Triple (tower k) (tower (k+1)) (tower (k+2)) := by
  have d := (tower_lt k).ne'
  change (if short k then tower k else tower (k+1)) = tower k ↔ short k = true
  split <;> simp_all

theorem start_le (h : Triple p x y) (v : x < y) (u : 2 ≤ p)
    (w : tower k * p ≤ x) (b : y ≤ tower (k+2)) : start k ≤ p := by
  by_cases a : short k = true
  · rw [start,if_pos a]
    exact lower h v u w b
  rw [start,if_neg a]
  by_contra! d
  obtain ⟨e,j,r⟩ := small h v u w b d
  rw [e,j,r] at h
  exact a h

theorem start_bounds (k : ℕ) : tower k ≤ start k ∧ start k ≤ tower (k+1) := by
  have := (tower_lt k).le
  rw [start]
  split <;> omega

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.small
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.large
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.start_le
