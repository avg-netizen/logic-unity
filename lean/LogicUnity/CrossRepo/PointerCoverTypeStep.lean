import LogicUnity.CrossRepo.PointerCoverTypeIndex

/-!
# Moving sections with arbitrary lists of code arguments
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

def digitsOf (xs : List QiCode) : Cnf := xs.map (fun A => (some (desc A),0))

theorem digitsOf_ok (xs : List QiCode) : PrintableSum 0 (digitsOf xs) := by
  induction xs with
  | nil => trivial
  | cons A _ h => exact ⟨desc_print A,h⟩

noncomputable def weight (xs : List QiCode) : K := (xs.map raw).sum

theorem weight_cons (A : QiCode) (xs : List QiCode) :
    weight (A::xs) = raw A + weight xs := List.sum_cons ..

theorem weight_append (xs ys : List QiCode) :
    weight (xs++ys) = weight xs + weight ys := by simp [weight]

theorem weight_one (A : QiCode) : weight [A] = raw A := by simp [weight]

theorem digitsOf_val (xs : List QiCode) : cnfVal E (digitsOf xs) = weight xs := by
  induction xs with
  | nil => rfl
  | cons A xs h =>
    change (ω:K) ^ ((desc A).val E + 0) + cnfVal E (digitsOf xs) = _
    rw [h,weight_cons,add_zero,desc_eq,raw_eps]

def name (A B : QiCode) (xs : List QiCode) :=
  realize 0 (.move 0 (desc A) (desc B) (digitsOf xs))

theorem name_ok (A B : QiCode) (xs : List QiCode) : (name A B xs).legal :=
  (realize_spec epsilon_jump (i := 0)
    (u := .move 0 (desc A) (desc B) (digitsOf xs))
    ⟨le_rfl,desc_print A,desc_print B,digitsOf_ok xs⟩).1

def step (A B : QiCode) (xs : List QiCode) : QiCode :=
  ⟨emitTape (epsStep 5) (name A B xs),standard_emit epsilon_jump (name_ok A B xs)⟩

theorem step_val (A B : QiCode) (xs : List QiCode) :
    raw (step A B xs) = sectionAfter E (raw A) (raw B) (weight xs) := by
  have h := (realize_spec epsilon_jump (i := 0)
    (u := .move 0 (desc A) (desc B) (digitsOf xs))
    ⟨le_rfl,desc_print A,desc_print B,digitsOf_ok xs⟩).2
  rw [Expr.val,desc_eq,desc_eq,digitsOf_val] at h
  exact (value_pack epsilon_jump (name_ok A B xs)).trans h

theorem step_mem (A B : QiCode) (xs : List QiCode) :
    raw A < raw (step A B xs) ∧
    raw (step A B xs) ∈ Set.range (level (raw A) E (raw B)) := by
  rw [step_val]
  exact (section_tail epsilon_jump.normal epsilon_jump.eps _ _ _).mp ⟨_,rfl⟩

theorem step_mono (A B : QiCode) (u : weight xs < weight ys) :
    idx (step A B xs) < idx (step A B ys) := by
  rw [idx_iff,step_val,step_val]
  exact (section_normal epsilon_jump.normal epsilon_jump.eps _ _).strictMono u

theorem strict_third (A B C D : QiCode) (v : idx C < idx D) :
    idx (step A B [C]) < idx (step A B [D]) :=
  step_mono _ _ (by rw [weight_one,weight_one];exact idx_iff.mp v)

theorem weight_le (A B : QiCode) (xs : List QiCode) :
    weight xs ≤ raw (step A B xs) := by
  rw [step_val]
  exact (section_normal epsilon_jump.normal epsilon_jump.eps _ _).strictMono.le_apply

#print axioms digitsOf_val
#print axioms step_val
#print axioms step_mem
#print axioms strict_third
#print axioms weight_le

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
