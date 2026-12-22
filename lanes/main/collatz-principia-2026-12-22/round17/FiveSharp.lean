import FiveCap

/-! Exact threshold for eventual width-five parity prices. -/
namespace TernaryReturn.WidthFive

private theorem lead_exists {n : ℕ} (hn : 81 ≤ n) : ∃ p j : ℕ, lead n p (j+1) := by
  have hh : 4 ≤ Nat.log 3 n :=
    le_trans (by decide : 4 ≤ Nat.log 3 81) (Nat.log_mono_right hn)
  let j := Nat.log 3 n - 4
  let z := 3^(j+1)
  have hz : 0 < z := by unfold z; positivity
  have he : Nat.log 3 n = j+1+3 := by unfold j; omega
  have hl := Nat.pow_log_le_self 3 (by omega : n ≠ 0)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  rw [he, pow_add 3 (j+1) 3, mul_comm] at hl
  rw [he, show (j+1+3).succ = (j+1)+4 by omega, pow_add 3 (j+1) 4, mul_comm] at hu
  exact ⟨n/z, j, (Nat.le_div_iff_mul_le hz).mpr hl,
    (Nat.div_lt_iff_lt_mul hz).mpr hu, Nat.div_mul_le_self n z,
    (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)⟩

private theorem graph :
    ∀ p : Fin 81, 27 ≤ p.val →
      (p.val < 54 →
        potential (3*p.val/2) + 11 ≤ potential p.val + 7 ∧
        potential (3*p.val/2+1) + 11 ≤ potential p.val + 7) ∧
      (54 ≤ p.val → potential (p.val/2) ≤ potential p.val + 7) := by
  decide +kernel

private theorem strip {p m j : ℕ} (hp : 27 ≤ p) (hp' : p < 81)
    (h : if p < 54 then
      3*p*3^j ≤ 2*m ∧ 2*m < (3*p+3)*3^j
    else p*3^j ≤ 2*m ∧ 2*m < (p+1)*3^j) :
    ∃ q, lead m q j ∧ potential q + 11*(if p < 54 then 1 else 0) ≤ potential p + 7 := by
  let q := m/3^j
  have hz : 0 < 3^j := by positivity
  have lo : q*3^j ≤ m := Nat.div_mul_le_self ..
  have hi : m < (q+1)*3^j := (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _)
  obtain ⟨g₀,g₁⟩ := graph ⟨p,hp'⟩ hp
  by_cases hx : p < 54
  · rw [if_pos hx] at h ⊢
    obtain ⟨l,u⟩ := h
    have hl : 3*p < 2*(q+1) := Nat.lt_of_mul_lt_mul_right
      (a := 3^j) (by linarith)
    have hu : 2*q < 3*p+3 := Nat.lt_of_mul_lt_mul_right
      (a := 3^j) (by linarith)
    refine ⟨q,⟨by omega,by omega,lo,hi⟩,?_⟩
    have he : q = 3*p/2 ∨ q = 3*p/2+1 := by omega
    rcases he with he|he
    · rw [he]; exact (g₀ hx).1
    · rw [he]; exact (g₀ hx).2
  · rw [if_neg hx] at h ⊢
    obtain ⟨l,u⟩ := h
    have hl : p < 2*(q+1) := Nat.lt_of_mul_lt_mul_right
      (a := 3^j) (by linarith)
    have hu : 2*q < p+1 := Nat.lt_of_mul_lt_mul_right
      (a := 3^j) (by linarith)
    refine ⟨q,⟨by omega,by omega,lo,hi⟩,?_⟩
    rw [show q = p/2 by omega, mul_zero, add_zero]
    exact g₁ (by change 54 ≤ p; omega)

theorem price_step {n : ℕ} (hn : 81 ≤ n) :
    score fee (fun _ => 0) (T n) - score fee (fun _ => 0) n ≤
      7 - 11 * ((n%2 : ℕ) : ℝ) := by
  obtain ⟨p,j,h⟩ := lead_exists hn
  have hd := score_formula h
  obtain ⟨hp,hp',hl,hu⟩ := h
  let d := if p < 54 then 1 else 0
  let i := j + (1-d) + n%2
  have ht : if p < 54 then
      3*p*3^i ≤ 2*T n ∧ 2*T n < (3*p+3)*3^i
    else p*3^i ≤ 2*T n ∧ 2*T n < (p+1)*3^i := by
    have hpow : 0 < 3^j := by positivity
    by_cases e : n%2 = 0
    · have step : 2*T n = n := by unfold T; split <;> omega
      rw [step]
      by_cases a : p < 54
      · rw [if_pos a, show i = j by simp [i,d,a,e]]
        rw [pow_succ] at hl hu
        constructor <;> linarith
      · rw [if_neg a, show i = j+1 by simp [i,d,a,e]]
        exact ⟨hl,hu⟩
    · have step : 2*T n = 3*n+1 := by unfold T; split <;> omega
      have he : n%2 = 1 := by omega
      rw [step]
      by_cases a : p < 54
      · rw [if_pos a, show i = j+1 by simp [i,d,a,he]]
        constructor <;> linarith
      · rw [if_neg a, show i = j+1+1 by simp [i,d,a,he], pow_succ 3 (j+1)]
        constructor <;> linarith
  obtain ⟨q,hq,cap⟩ := strip hp hp' ht
  have hi : i + d = j+1 + n%2 := by unfold i d; split <;> omega
  have hr : (i : ℝ) + d = (j : ℝ) + 1 + ((n%2 : ℕ) : ℝ) := by exact_mod_cast hi
  have hc : (potential q : ℝ) + 11*d ≤ (potential p : ℝ) + 7 := by exact_mod_cast cap
  rw [hd, score_formula hq, Nat.cast_add j 1, Nat.cast_one]
  linarith


private theorem scale_pay (v : ℝ) (i : ℕ) (ws : List Window) :
    pay (fun w => v * fee w) (fun _ => 0) i ws =
    v * pay fee (fun _ => 0) i ws := by
  induction ws generalizing i with
  | nil => simp [pay]
  | cons w ws ih => rw [pay, pay, ih]; ring

/-- Exact feasibility boundary. There is no lower-bound requirement on the score. -/
theorem sharp (u v : ℝ) (hv : 0 ≤ v) :
    (∃ (A B : Fees) (X : ℕ), ∀ n : ℕ, X < n →
        score A B (T n) - score A B n ≤ u - v * ((n%2 : ℕ) : ℝ)) ↔
    7*v ≤ 11*u := by
  constructor
  · rintro ⟨A,B,X,h⟩
    by_contra! bad
    obtain ⟨n,hn,e⟩ := Example.violates A B X u v bad
    exact e.not_ge (h n hn)
  · intro hu
    refine ⟨fun w => (v/11) * fee w, fun _ => 0, 80, ?_⟩
    intro n hn
    have bound := mul_le_mul_of_nonneg_left (price_step hn)
      (show 0 ≤ v/11 by positivity)
    unfold score at bound ⊢
    rw [scale_pay, scale_pay]
    linarith

#print axioms price_step
#print axioms sharp
end TernaryReturn.WidthFive
