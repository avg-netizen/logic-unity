import FivePrice
import Mathlib.Tactic.Positivity

/-! A matching width-five score at the exact critical price. -/
namespace TernaryReturn.WidthFive

open Digit

/-- The leading four trits, read as an integer from 27 through 80. -/
def lead (n p j : ℕ) : Prop := 27 ≤ p ∧ p < 81 ∧ p * 3^j ≤ n ∧ n < (p+1)*3^j

def potential (p : ℕ) : ℕ :=
  if p < 29 then 10 else
  if p < 32 then 9 else
  if p < 36 then 8 else
  if p < 39 then 7 else
  if p < 43 then 6 else
  if p < 48 then 5 else
  if p < 54 then 4 else
  if p < 58 then 3 else
  if p < 64 then 2 else
  if p < 72 then 1 else 0

def tritVal : Digit → ℕ
  | zero => 0
  | one => 1
  | two => 2
  | _ => 0

theorem tri_val (n : ℕ) (hn : n < 3) : tritVal (trit n) = n := by
  unfold trit
  split <;> (try split) <;> simp [tritVal] <;> omega

@[simp] theorem tri_ne (n : ℕ) : trit n ≠ high := by
  unfold trit
  split <;> (try split) <;> simp

/-- Pay the potential only at the second-to-last genuine trit. -/
def tip (w : Window) : ℕ :=
  if w.getD 4 low = high ∧ w.getD 3 low ≠ high then
    potential (tritVal (w.getD 0 low) + 3*tritVal (w.getD 1 low) +
      9*tritVal (w.getD 2 low) + 27*tritVal (w.getD 3 low))
  else 0

def bonus : List Window → ℕ
  | [] => 0
  | w :: ws => tip w + bonus ws

private theorem base_bonus (p : ℕ) (hp : 27 ≤ p) (hp' : p < 81) (a b : Digit) :
    bonus (windows a b (digits p)) = potential p := by
  have e : digits p = [trit (p%3),trit ((p/3)%3),trit ((p/3/3)%3),trit (p/3/3/3)] := by
    rw [digits, Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < p),
      Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < p/3),
      Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < p/3/3),
      Nat.digits_of_lt 3 (p/3/3/3) (by omega) (by omega)]
    rfl
  rw [e]
  simp [windows, bonus, tip, List.getD, List.headD, tri_val _ (by omega : p%3 < 3),
    tri_val _ (by omega : p/3%3 < 3), tri_val _ (by omega : p/3/3%3 < 3),
    tri_val _ (by omega : p/3/3/3 < 3)]
  congr 1
  omega

private theorem digits_size {n p j : ℕ} (h : lead n p j) :
    (digits n).length = j+4 := by
  obtain ⟨a,b,c,d⟩ := h
  have lo : 3^(j+3) ≤ n := by
    rw [pow_add, mul_comm]
    exact (Nat.mul_le_mul_right _ a).trans c
  have hi : n < 3^(j+3+1) := by
    rw [Nat.add_assoc, pow_add, mul_comm]
    exact d.trans_le (Nat.mul_le_mul_right _ b)
  have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) lo)
  have hl := Nat.pow_log_le_self 3 hn
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  have eq : Nat.log 3 n = j+3 := by
    apply le_antisymm
    · by_contra! bad
      exact (hi.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) bad).trans hl))
    · by_contra! bad
      exact (hh.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) bad).trans lo))
  rw [digits, List.length_map, Nat.length_digits _ _ (by decide) hn, eq]

theorem lead_bonus {n p j : ℕ} (h : lead n p j) (a b : Digit) :
    bonus (windows a b (digits n)) = potential p := by
  induction j generalizing n a b with
  | zero =>
    obtain ⟨h1,h2,h3,h4⟩ := h
    simp only [pow_zero, mul_one] at h3 h4
    rw [show n = p by omega]
    exact base_bonus _ h1 h2 _ _
  | succ j ih =>

    obtain ⟨h1,h2,h3,h4⟩ := h
    rw [pow_succ, ← mul_assoc] at h3 h4
    have hm : lead (n/3) p j :=
      ⟨h1,h2,(Nat.le_div_iff_mul_le (by decide)).mpr h3,
        (Nat.div_lt_iff_lt_mul (by decide)).mpr h4⟩
    have hp : 0 < p := by omega
    have hn : 0 < n := lt_of_lt_of_le (by positivity) h3
    have e : digits n = trit (n%3) :: digits (n/3) := by
      rw [digits, Nat.digits_def' (by decide : 1 < 3) hn]
      rfl
    rw [e, windows, bonus, ih hm]
    have e' : (digits (n/3)).tail.headD high ≠ high := by
      have hsize := digits_size hm
      unfold digits at hsize ⊢
      generalize Nat.digits 3 (n/3) = ds at *
      cases ds with
      | nil => simp at hsize
      | cons x xs =>
        cases xs with
        | nil => simp at hsize
        | cons y ys => exact tri_ne y
    simp at e'
    simp [tip, List.getD, e']

private theorem windows_length (a b : Digit) (ds : List Digit) :
    (windows a b ds).length = ds.length := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih => rw [windows, List.length_cons, List.length_cons, ih]

def fee : Fees := fun w => (tip w : ℝ) - 11

private theorem pay_bonus (i : ℕ) (ws : List Window) :
    pay fee (fun _ => 0) i ws = (bonus ws : ℝ) - 11 * ws.length := by
  induction ws generalizing i with
  | nil => simp [pay, bonus]
  | cons w ws ih =>
    rw [pay, bonus, List.length_cons, ih]
    unfold fee
    push_cast
    ring

theorem score_formula {n p j : ℕ} (h : lead n p j) :
    score fee (fun _ => 0) n = (potential p : ℝ) - 11 * ((j : ℝ)+4) := by
  rw [score, pay_bonus, lead_bonus h, windows_length, digits_size h]
  push_cast
  rfl

end TernaryReturn.WidthFive
