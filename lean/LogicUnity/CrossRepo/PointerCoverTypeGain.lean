import LogicUnity.CrossRepo.PointerCoverTypeStep

/-!
# An exponential lower bound on the number of distinct predecessors
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration

open Ordinal
open scoped Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawBLPWellFormed
open BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy
open Diagram (fill baseStep following)
variable {T L : ℕ → Pat} {F : K → K} {d i j k n o : ℕ}
variable {P Q U V : Pat} {p q : Mixed} {w : Word}
open Script
variable {S : ℕ → Pat} {G : K → K} {x y : K} {r : Ordering}
variable {u v a b c e : Expr} {s t : Cnf} {f g : NONote}
open TransfiniteVeblenCodeSem (Diag FixAll sec_fix sec_zero_coef base_fix_of_sec)
open Alexander313.Carlson (coreBound)
variable {a' b' : Expr} {m : ℕ}
open TransfiniteVeblenCodeSem (Sec mem_range_sec)
variable {t' δ α β γ : K}
variable {A B C D H : QiCode}
variable {xs ys : List QiCode}

theorem raw_pos (A : QiCode) : 0 < raw A := (zero_lt_one.trans strong).trans_le (raw_min A)

theorem weight_pos (xs : List QiCode) (A : QiCode) : weight xs < weight (xs++[A]) := by
  rw [weight_append,weight_one]
  exact lt_add_of_pos_right _ (raw_pos A)

theorem partial_sums (A B : QiCode) (v : raw D < raw C)
    (h : ∀ xs, idx (step A B xs) + y ≤ idx (step A B (xs++[D])))
    (xs : List QiCode) (n : ℕ) :
    ∃ ys, weight ys < raw C ∧
      idx (step A B xs) + y * n ≤ idx (step A B (xs++ys)) := by
  induction n with
  | zero => exact ⟨[],raw_pos C,by simp⟩
  | succ n ih =>
    obtain ⟨ys,l,r⟩ := ih
    refine ⟨ys++[D],by rw [weight_append,weight_one];exact raw_add l v,?_⟩
    rw [Nat.cast_succ,mul_add_one,← add_assoc,← List.append_assoc]
    exact (add_le_add_left r _).trans (h _)

theorem limit_sums (A B : QiCode) (v : raw D < raw C) (l : 0 < y)
    (h : ∀ xs, idx (step A B xs) + y ≤ idx (step A B (xs++[D])))
    (xs : List QiCode) :
    idx (step A B xs) + y * ω ≤ idx (step A B (xs++[C])) := by
  apply (((isNormal_add_right _).comp (isNormal_mul_right l)).le_iff_forall_le
    isSuccLimit_omega0).mpr
  intro i t
  obtain ⟨n,rfl⟩ := lt_omega0.mp t
  obtain ⟨ys,b,r⟩ := partial_sums A B v h xs n
  refine r.trans (step_mono A B ?_).le
  rw [weight_append,weight_append,weight_one]
  exact (isNormal_add_right _).strictMono b

theorem gain (A B C : QiCode) (xs : List QiCode) :
    idx (step A B xs) + (ω:K)^(idx C) ≤ idx (step A B (xs++[C])) := by
  suffices l : ∀ x : K, ∀ D, idx D = x → ∀ ys,
      idx (step A B ys) + (ω:K)^x ≤ idx (step A B (ys++[D])) from l _ C rfl _
  intro x
  induction x using Ordinal.limitRecOn with
  | zero =>
    intro D _ ys
    rw [opow_zero]
    exact Order.succ_le_iff.mpr (step_mono A B (weight_pos _ _))
  | add_one x ih =>
    intro D d ys
    have h : x < idx D := by rw [d];exact lt_add_one _
    obtain ⟨J,a⟩ := exists_at (h.trans (idx_lt _))
    rw [opow_add,opow_one]
    exact limit_sums A B (idx_iff.mp (a.trans_lt h)) (opow_pos _ omega0_pos) (ih J a) ys
  | limit x l ih =>
    intro D d ys
    apply (((isNormal_add_right _).comp (isNormal_opow one_lt_omega0)).le_iff_forall_le l).mpr
    intro i r
    have v := r.trans_eq d.symm
    obtain ⟨J,a⟩ := exists_at (v.trans (idx_lt _))
    refine (ih i r J a ys).trans (step_mono A B ?_).le
    rw [weight_append,weight_append,weight_one,weight_one]
    exact (isNormal_add_right _).strictMono (idx_iff.mp (a.trans_lt v))

theorem exponential (A B C : QiCode) :
    (ω:K)^(idx C) ≤ idx (step A B [C]) := le_add_self.trans (gain A B C [])

#print axioms partial_sums
#print axioms limit_sums
#print axioms gain
#print axioms exponential

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
