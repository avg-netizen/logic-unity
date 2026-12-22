import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A constructive pigeonhole bound for 3^r / 2^t near one. -/
namespace TernaryReturn.Visibility

private theorem bin_bounds (K n : ℕ) (hK : K > 0) (hn : n > 0) :
    K ≤ K*n / 2^(Nat.log 2 n) ∧ K*n / 2^(Nat.log 2 n) < 2*K := by
  have lo := Nat.pow_log_le_self 2 hn.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ] at hi
  constructor
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.mul_le_mul_left K lo)
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hi hK) (by ring)

private theorem near_ratio {a b u v K m : ℕ}
    (hv : 0 < v) (hK : 0 < K) (hk : K ≤ m)
    (hl : m * v ≤ K*b) (hh : K*a < (m+1)*u) :
    K * (a * v) < (K+1) * (b * u) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hh hv
  have h₂ := Nat.mul_le_mul_right u hl
  have h₃ : K * u * v ≤ K * b * u := by
    have : K * v ≤ K * b := (Nat.mul_le_mul_right v hk).trans hl
    exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right u this)
  have h₄ : u*v ≤ b*u := Nat.le_of_mul_le_mul_left
    (show K*(u*v) ≤ K*(b*u) by simpa only [mul_assoc] using h₃) hK
  linarith

theorem scales (K c : ℕ) (hk : 0 < K) :
    ∃ r t : ℕ, c < r ∧ r ≤ (c+1)*K ∧ r ≤ t ∧
      K*3^r < (K+1)*2^t ∧ K*2^t < (K+1)*3^r := by
  let f (i : Fin (K+1)) := 3^((c+1)*i.val)
  let g (i : Fin (K+1)) := Nat.log 2 (f i)
  let q (i : Fin (K+1)) := K * f i / 2^(g i)
  have hb (i) : K ≤ q i ∧ q i < 2*K :=
    bin_bounds K (f i) hk (by unfold f; positivity)
  let box (i : Fin (K+1)) : Fin K := ⟨q i - K, by have := hb i; omega⟩
  have : ∃ i j, i < j ∧ box i = box j := by
    obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,eq⟩ := this
  have same : q i = q j := by
    have h := congrArg Fin.val eq
    change q i - K = q j - K at h
    have hi := hb i
    have hj := hb j
    omega
  let r := (c+1)*(j.val-i.val)
  have pos : c < r := by
    have e : 1 ≤ j.val-i.val := by omega
    exact Nat.lt_of_succ_le (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (c+1) e)
  have bound : r ≤ (c+1)*K := Nat.mul_le_mul_left _ (by omega)
  have ratio : f j = f i * 3^r := by
    unfold f r
    rw [← pow_add, ← Nat.left_distrib, Nat.add_sub_of_le (by exact hij.le)]
  have ht : g i + r ≤ g j := by
    have e : 2^(g i+r) < 2^(g j+1) := by
      rw [pow_add]
      apply lt_of_le_of_lt _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (f j))
      rw [ratio]
      exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by unfold f; positivity))
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    exact le_of_not_gt (fun bad => e.not_ge (Nat.pow_le_pow_right (by decide) bad))
  let t := g j - g i
  have ex : 2^g j = 2^g i * 2^t := by rw [← pow_add]; congr 1; unfold t; omega
  refine ⟨r,t,pos,bound,by unfold t; omega,?_⟩
  have lo (a) : q a * 2^g a ≤ K*f a := Nat.div_mul_le_self _ _
  have up (a) : K*f a < (q a+1)*2^g a :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have d1 := near_ratio (u := 2^g j) (v := 2^g i) (by positivity)
    hk (hb i).1 (lo i) (by rw [same]; exact up j)
  have d2 := near_ratio (u := 2^g i) (v := 2^g j) (by positivity)
    hk (hb j).1 (lo j) (by rw [← same]; exact up i)
  rw [ratio, ex] at d1 d2
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := f i * 2^g i)
    linarith
  · apply Nat.lt_of_mul_lt_mul_left (a := f i * 2^g i)
    linarith

end TernaryReturn.Visibility
