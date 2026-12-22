import FiveWindows

/-! A small coefficient checker for width-five scores. Each trie path
stores a count and a sum of positions, both with multiplicities. -/
namespace TernaryReturn.WidthFive

open Digit

inductive Tree where
  | empty
  | node (count pos : ℕ) (z o t l h : Tree)
  deriving DecidableEq

namespace Tree

def increment (a b : ℕ) : Tree → Tree
  | empty => node a b empty empty empty empty empty
  | node v w z o t l h => node (a+v) (b+w) z o t l h

def atChild (f : Tree → Tree) (v w : ℕ) (z o t l h : Tree) : Digit → Tree
  | zero => node v w (f z) o t l h
  | one => node v w z (f o) t l h
  | two => node v w z o (f t) l h
  | low => node v w z o t (f l) h
  | high => node v w z o t l (f h)

def onChild (d : Digit) (f : Tree → Tree) : Tree → Tree
  | empty => atChild f 0 0 empty empty empty empty empty d
  | node v w z o t l h => atChild f v w z o t l h d

def insert (a b : ℕ) : Window → Tree → Tree
  | [] => increment a b
  | d :: ds => onChild d (insert a b ds)

def worth (A B : Fees) : Tree → ℝ
  | empty => 0
  | node v w z o t l h =>
      v * A [] + w * B [] +
      worth (fun a => A (zero :: a)) (fun a => B (zero :: a)) z +
      worth (fun a => A (one :: a)) (fun a => B (one :: a)) o +
      worth (fun a => A (two :: a)) (fun a => B (two :: a)) t +
      worth (fun a => A (low :: a)) (fun a => B (low :: a)) l +
      worth (fun a => A (high :: a)) (fun a => B (high :: a)) h

theorem worth_insert (A B : Fees) (a b : ℕ) (w : Window) (t : Tree) :
    worth A B (insert a b w t) = a * A w + b * B w + worth A B t := by
  induction w generalizing t A B with
  | nil => cases t <;> simp only [insert, increment, worth, Nat.cast_add] <;> ring
  | cons d ds ih =>
    cases t <;> cases d <;>
      simp only [insert, onChild, atChild, worth, ih, Nat.cast_zero] <;> ring

def addAll (m i : ℕ) : List Window → Tree → Tree
  | [] => id
  | w :: ws => fun t => insert m (m*i) w (addAll m (i+1) ws t)

theorem worth_addAll (A B : Fees) (m i : ℕ) (ws : List Window) (t : Tree) :
    worth A B (addAll m i ws t) = m * pay A B i ws + worth A B t := by
  induction ws generalizing i with
  | nil => simp [addAll, pay]
  | cons w ws ih =>
    rw [addAll, worth_insert, ih, pay, Nat.cast_mul]
    ring

end Tree

structure Row where
  n : ℕ
  weight : ℕ

def side (after : Bool) (n : ℕ) : ℕ := if after then T n else n

/-- Bounded recursion solely for computing the concrete digits. -/
def compute : ℕ → ℕ → List Digit
  | 0, _ => []
  | k+1, n => if n = 0 then [] else trit (n%3) :: compute k (n/3)

theorem compute_eq (k n : ℕ) (h : n < 3^k) : compute k n = digits n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [compute, digits, show n = 0 by omega]
  | succ k ih =>
    rw [compute]
    by_cases hn : n = 0
    · simp [hn, digits]
    rw [if_neg hn]
    rw [pow_succ] at h
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr h)]
    unfold digits
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < n)]
    rfl

def validRow (r : Row) : Bool :=
  decide (0 < r.n) && decide (0 < r.weight) &&
  decide (r.n < 3^32) && decide (T r.n < 3^32)

def histogram (after : Bool) : List Row → Tree
  | [] => .empty
  | u :: us => Tree.addAll u.weight 0 (core (trit (2*(u.n%2)))
      (compute 32 (side after u.n))) (histogram after us)

def total (f : ℕ → ℝ) : List Row → ℝ
  | [] => 0
  | u :: us => u.weight * f u.n + total f us

def localScore (A B : Fees) (after : Bool) (n : ℕ) :=
  pay A B 0 (core (trit (2*(n%2))) (digits (side after n)))

theorem histogram_sound (A B : Fees) (after : Bool) (rs : List Row)
    (ok : rs.all validRow = true) :
    Tree.worth A B (histogram after rs) = total (localScore A B after) rs := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have hh := ok.1
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at hh
    have h : side after u.n < 3^32 := by cases after; exact hh.1.2; exact hh.2
    rw [histogram, Tree.worth_addAll, compute_eq _ _ h, ih ok.2, total]
    rfl

theorem total_sub (f g : ℕ → ℝ) (rs : List Row) :
    total (fun n => f n - g n) rs = total f rs - total g rs := by
  induction rs with
  | nil => simp [total]
  | cons u us ih => simp only [total, ih]; ring

theorem delta (A B : Fees) (k : ℕ) (rs : List Row) (ok : rs.all validRow = true) :
    total (fun n => score A B (T (start k n)) - score A B (start k n)) rs =
    total (fun n => localScore (translate A B (k+2)) B true n -
                     localScore (translate A B (k+2)) B false n) rs := by
  induction rs with
  | nil => rfl
  | cons u us ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have hh := ok.1
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [total, total, step_delta A B k u.n hh.1.1.1, ih ok.2]
    rfl

/-- A single trie equality suffices simultaneously for every padding length. -/
theorem balanced {rs : List Row} (ok : rs.all validRow = true)
    (hc : histogram true rs = histogram false rs) (A B : Fees) (k : ℕ) :
    total (fun n => score A B (T (start k n)) - score A B (start k n)) rs = 0 := by
  rw [delta _ _ _ _ ok, total_sub, ← histogram_sound _ _ _ _ ok,
      ← histogram_sound _ _ _ _ ok, hc, sub_self]

#print axioms balanced
end TernaryReturn.WidthFive
