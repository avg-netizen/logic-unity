import LogicUnity.CrossRepo.PointerCoverTypeRaise

/-!
# Lower bound by the first fixed point of the quaternary section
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
open TransfiniteVeblenCodeSem (sec_normal sec_pos diag_normal range_sec_base)
open TransfiniteVeblenCodeFinite (fin_sec_eq)
noncomputable section

/-- The only exception to the promotion argument is the first code.
Omitting that one point costs no order type. -/
theorem shifted_lt (A : QiCode) : 1 + idx A < size :=
  ((isNormal_add_right 1).strictMono (idx_lt A)).trans_eq
    (one_add_of_omega0_le (omega0_le_of_isSuccLimit size_limit))

theorem gate_below (x : K) (h : x < size) : gate x < size := by
  obtain ⟨C,rfl⟩ := exists_at h
  choose f w using fun A => exists_at (shifted_lt A)
  have v : ∀ A B, idx A < idx B → idx (promote (f A)) < idx (promote (f B)) := by
    intro A B u
    apply promote_strict
    rw [w,w]
    exact (isNormal_add_right 1).strictMono u
  have l (A : QiCode) : idx (promote (f A)) ∈ Set.range gate := by
    apply promote_gate
    rw [w]
    exact zero_lt_one.trans_le le_self_add
  exact (list_range gate_normal v l C).trans_lt (idx_lt _)

theorem gate_size : gate size = size := closed_limit gate_normal size_limit gate_below

theorem target_fixed : gate target = target :=
  (mem_range_deriv gate_normal).mp ⟨0,rfl⟩

theorem target_least (v : gate x = x) : target ≤ x := by
  obtain ⟨y,rfl⟩ := (mem_range_deriv gate_normal).mpr v
  exact (isNormal_deriv gate).monotone zero_le

theorem lower : target ≤ size := target_least gate_size

#print axioms gate_below
#print axioms gate_size
#print axioms target_fixed
#print axioms target_least
#print axioms lower

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
