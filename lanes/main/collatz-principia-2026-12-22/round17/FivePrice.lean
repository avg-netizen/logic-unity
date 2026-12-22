import FiveData

/-! A member of the family above every prescribed floor violates any
    proposed price with 11 times the allowance below 7 times the odd charge. -/
namespace TernaryReturn.WidthFive

def mass : List Row → ℕ
  | [] => 0
  | a :: as => a.weight + mass as

def oddMass : List Row → ℕ
  | [] => 0
  | a :: as => a.weight * (a.n % 2) + oddMass as

theorem price_total (u v : ℝ) (rs : List Row) :
    total (fun n => u - v * ((n%2 : ℕ) : ℝ)) rs =
    mass rs * u - oddMass rs * v := by
  induction rs with
  | nil => simp [total, mass, oddMass]
  | cons a as ih =>
    rw [total, mass, oddMass, ih]
    push_cast
    ring

theorem total_le (f g : ℕ → ℝ) (rs : List Row)
    (h : ∀ a ∈ rs, f a.n ≤ g a.n) : total f rs ≤ total g rs := by
  induction rs with
  | nil => exact le_rfl
  | cons a as ih =>
    rw [total, total]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h a List.mem_cons_self) (Nat.cast_nonneg _))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

namespace Example
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem ratio : 0 < mass rows ∧ 11 * oddMass rows = 7 * mass rows := by decide +kernel

theorem violates (A B : Fees) (X : ℕ) (u v : ℝ) (h : 11*u < 7*v) :
    ∃ n : ℕ, X < n ∧ u - v * ((n%2 : ℕ) : ℝ) < score A B (T n) - score A B n := by
  by_contra! contra
  have hle : total (fun n => score A B (T (start X n)) - score A B (start X n)) rows ≤
      total (fun n => u - v * ((n%2 : ℕ) : ℝ)) rows := by
    apply total_le
    intro a ha
    have hv := List.all_eq_true.mp valid a ha
    simp only [validRow, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hbig : X < start X a.n :=
      lt_of_lt_of_le (by omega : X < X+4+a.n) (extend_ge _ _ _ hv.1.1.1)
    have hc := contra _ hbig
    rw [show start X a.n % 2 = a.n % 2 from parity _ _ _ rfl] at hc
    exact hc
  rw [balance, price_total] at hle
  have hpos : 0 < (mass rows : ℝ) := by exact_mod_cast ratio.1
  have he : 11 * (oddMass rows : ℝ) = 7 * (mass rows : ℝ) := by exact_mod_cast ratio.2
  have ht := mul_lt_mul_of_pos_left h hpos
  linarith [congrArg (fun x : ℝ => x*v) he]

theorem five_eight (A B : Fees) (X : ℕ) :
    ∃ n : ℕ, X < n ∧ 5 - 8 * ((n%2 : ℕ) : ℝ) < score A B (T n) - score A B n :=
  violates A B X 5 8 (by norm_num)

#print axioms balance
#print axioms ratio
#print axioms violates
#print axioms five_eight

end Example
end TernaryReturn.WidthFive
