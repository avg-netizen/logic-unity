import LogicUnity.CrossRepo.PointerCoverTypeReflect

/-!
# The exact order type of all canonical Mixed tape presentations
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
variable {X Y Z x' y' z z' : K}
variable {f' : NONote}
noncomputable section

/-- This ordinal assignment is used to prove the upper bound.
The code domain and comparison remain the executable ones. -/
def compact (A : QiCode) := small 0 (desc A)

theorem compact_iff (A B : QiCode) : raw A < raw B ↔ compact A < compact B := by
  rw [← desc_eq,← desc_eq B]
  exact reflects (u := desc A) (v := desc B) (i := 0)
    ⟨desc_print A,desc_clean A⟩ ⟨desc_print B,desc_clean B⟩

theorem compact_strict (A B : QiCode) (h : raw A < raw B) : compact A < compact B :=
  (compact_iff A B).mp h

theorem compact_lt (A : QiCode) : compact A < target := (small_bounds _ _).2

theorem upper : size ≤ target := size_upper compact_strict compact_lt

theorem type_exact : size = target := le_antisymm upper lower

/-- The argument is a running fourth coordinate. This theorem is about
the order type of the actual comparison with duplicate ranks removed. -/
theorem qi_type :
    Ordinal.type (before (B := epsStep 5)) = Ordinal.deriv
      (FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0]) 0 := by
  change size = _
  rw [type_exact,target,quaternary]
  rfl

theorem supported_type (g : Jumps T F) :
    @Ordinal.type (Code (T 5)) before (wellOrder g) =
      Ordinal.deriv (FiniteArityVeblen.V (fun x : K => (ω:K)^x) [1,0,0]) 0 := by
  letI : IsWellOrder (Code (T 5)) before := wellOrder g
  rw [← qi_type]
  exact Ordinal.type_eq.mpr ⟨changeBase g epsilon_jump⟩

#print axioms compact_iff
#print axioms upper
#print axioms type_exact
#print axioms qi_type
#print axioms supported_type

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
