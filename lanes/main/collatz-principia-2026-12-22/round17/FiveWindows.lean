import Arithmetic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Width-five ternary scores, using distinct sentinels at the two ends.
    Digit order starts at the units place. -/
namespace TernaryReturn.WidthFive

inductive Digit where
  | zero | one | two | low | high
  deriving DecidableEq

open Digit

def trit (n : ℕ) : Digit := if n = 0 then zero else if n = 1 then one else two

def digits (n : ℕ) : List Digit := (Nat.digits 3 n).map trit

abbrev Window := List Digit
abbrev Fees := Window → ℝ

def windows (a b : Digit) : List Digit → List Window
  | [] => []
  | x :: xs =>
    [a,b,x,xs.headD high,xs.tail.headD high] :: windows b x xs

def pay (A B : Fees) (i : ℕ) : List Window → ℝ
  | [] => 0
  | w :: ws => (A w + i * B w) + pay A B (i+1) ws

def score (A B : Fees) (n : ℕ) : ℝ := pay A B 0 (windows low low (digits n))

theorem pay_append (A B : Fees) (i : ℕ) (u v : List Window) :
    pay A B i (u ++ v) = pay A B i u + pay A B (i+u.length) v := by
  induction u generalizing i with
  | nil => simp [pay]
  | cons w u ih =>
    rw [List.cons_append, pay, ih, pay, List.length_cons, add_assoc,
      show i+1+u.length = i+(u.length+1) by omega]
    simp only [add_assoc]

def translate (A B : Fees) (k : ℕ) : Fees := fun w => A w + k * B w

theorem pay_translate (A B : Fees) (i k : ℕ) (u : List Window) :
    pay A B (i+k) u = pay (translate A B k) B i u := by
  induction u generalizing i with
  | nil => rfl
  | cons w u ih =>
    rw [pay,pay,show i+k+1 = i+1+k by omega,ih]
    simp only [translate, Nat.cast_add]
    ring

/-- The parity parameter is held fixed on both ends of a step. -/
def extend (e : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => 3 * extend e k n + 2*e

theorem extend_ge (e k n : ℕ) (hn : 0 < n) : k+n ≤ extend e k n := by
  induction k with
  | zero => simp [extend]
  | succ k ih => rw [extend]; omega

theorem parity (e k n : ℕ) (he : n%2 = e) : extend e k n % 2 = e := by
  induction k with
  | zero => exact he
  | succ k ih => rw [extend]; omega

theorem commute (e k n : ℕ) (he : n%2 = e) :
    T (extend e k n) = extend e k (T n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [extend, extend, ← ih]
    have hp := parity e k n he
    unfold T
    split <;> split <;> omega

theorem digits_extend (e k n : ℕ) (he : e ≤ 1) (hn : 0 < n) :
    digits (extend e k n) = List.replicate k (trit (2*e)) ++ digits n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl := extend_ge e k n hn
    rw [extend, List.replicate_succ, List.cons_append, ← ih]
    unfold digits
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < 3*extend e k n + 2*e)]
    rw [show (3*extend e k n + 2*e)%3 = 2*e by omega,
      show (3*extend e k n + 2*e)/3 = extend e k n by omega]
    rfl

def core (d : Digit) (xs : List Digit) : List Window := windows d d (d :: d :: xs)

def front (d : Digit) (k : ℕ) : List Window :=
  [low,low,d,d,d] :: [low,d,d,d,d] :: List.replicate k [d,d,d,d,d]

private theorem repeat_windows (d : Digit) (k : ℕ) (xs : List Digit) :
    windows d d (List.replicate (k+2) d ++ xs) =
    List.replicate k [d,d,d,d,d] ++ core d xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k.succ+2 = (k+2)+1 by omega, List.replicate_succ,
      List.cons_append, windows, ih, List.replicate_succ, List.cons_append]
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
    rfl

theorem split_windows (d : Digit) (k : ℕ) (xs : List Digit) :
    windows low low (List.replicate (k+4) d ++ xs) = front d k ++ core d xs := by
  change windows low low (List.replicate ((k+2)+1+1) d ++ xs) = _
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
    windows, windows, repeat_windows]
  rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
  rfl

theorem split_score (A B : Fees) (k n e : ℕ) (he : e ≤ 1) (hn : 0 < n) :
    score A B (extend e (k+4) n) = pay A B 0 (front (trit (2*e)) k) +
    pay (translate A B (k+2)) B 0 (core (trit (2*e)) (digits n)) := by
  rw [score, digits_extend e _ _ he hn, split_windows, pay_append,
    show (front (trit (2*e)) k).length = k+2 by simp [front], pay_translate]

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by unfold T; split <;> omega

def start (k n : ℕ) : ℕ := extend (n%2) (k+4) n

theorem step_delta (A B : Fees) (k n : ℕ) (hn : 0 < n) :
    score A B (T (start k n)) - score A B (start k n) =
    pay (translate A B (k+2)) B 0 (core (trit (2*(n%2))) (digits (T n))) -
    pay (translate A B (k+2)) B 0 (core (trit (2*(n%2))) (digits n)) := by
  unfold start
  rw [commute _ _ _ rfl, split_score A B k (T n) _ (by omega) (T_pos hn),
    split_score A B k n _ (by omega) hn, add_sub_add_left_eq_sub]

#print axioms step_delta
end TernaryReturn.WidthFive
