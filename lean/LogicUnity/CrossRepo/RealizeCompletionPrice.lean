import LogicUnity.CrossRepo.RealizeTapePointwisePrice
import LogicUnity.CrossRepo.RealizeTapePointwiseBetween

/-!
# A triple can force an earlier entry to be large

Put D = 2^(2^k).  If p ≥ 2, D*p ≤ x, and p ↦ x ↦ y with y ≤ D^4,
then p ≥ D. The bound uses both the cost between towers and the
strict positive exponent in the general price bound.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion
open RealizeTapePointwise
namespace Force

variable {p x y k : ℕ}

theorem lower (h : Triple p x y) (v : x < y) (u : 2 ≤ p)
    (w : tower k * p ≤ x) (b : y ≤ tower (k+2)) :
    tower k ≤ p := by
  by_contra! d
  let a := p.log2
  have l : 2^a ≤ p := Nat.log2_self_le (by omega)
  have g : p < 2^(a+1) := Nat.lt_log2_self
  have f : 0 < a := by
    by_contra! j
    rw [show a = 0 by omega] at g
    omega
  have z : a < 2^k := exp_lt (l.trans_lt d)
  have t : 2*tower k ≤ x := (Nat.mul_le_mul_right (tower k) u).trans
    ((Nat.mul_comm ..).le.trans w)
  have s : tower (k+1) ≤ x := by
    by_contra! e
    have i : 2^a + 2^a ≤ x := by omega
    rw [pow_succ,Nat.mul_two] at g
    have j := h.back_interval (dvd_refl _) l g i v
    have c := j.back_exp (dvd_zero (2^k)) (Nat.zero_le _) (by omega)
      (by rw [Nat.zero_add];change tower k ≤ x;omega) v
    rw [pow_zero] at c
    exact (c.between v t e).not_ge b
  have m : 2^(a+2^k+1) ≤ x := (pow_le (by rw [pow_succ 2 k];omega)).trans s
  have r := (h.price v l g m).1
  have e := exp_le (r.trans b)
  omega

/-- The upper choice p = D² is attained with x = D³, y = D⁴. -/
theorem upper (k : ℕ) :
    Triple (tower (k+1)) (2^(2^(k+1)+2^k)) (tower (k+2)) := by
  have e : 2^(k+2) = 2^(k+1) + 2*2^k := by rw [pow_succ _ (k+1),pow_succ _ k];omega
  unfold tower
  rw [e]
  exact (geometric_iff (Nat.two_pow_pos k)).mpr ⟨k,rfl,dvd_refl _⟩

end Force
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.lower
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Force.upper
