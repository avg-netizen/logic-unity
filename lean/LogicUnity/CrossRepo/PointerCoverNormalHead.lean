import LogicUnity.CrossRepo.PointerCoverParseTransport

/-!
# Recovering the outer moving section from a nondegenerate rank
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal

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

noncomputable abbrev headVal (F : K → K) (i : ℕ) (a b : Expr) (s : Cnf) :=
  (Expr.move i a b s).val F

/-- The position is always strictly smaller. At a proper head neither
the coefficient nor the amount has swallowed the move. -/
structure Proper (F : K → K) (i : ℕ) (a b : Expr) (s : Cnf) : Prop where
  coeff : b.val F < headVal F i a b s
  last : cnfVal F s < headVal F i a b s

theorem head_data (h : Jumps T F) (i : ℕ) (a b : Expr) (s : Cnf) :
    a.val F < headVal F i a b s ∧
    headVal F i a b s ∈ Set.range (level (a.val F) (stage F i) (b.val F)) := by
  have j := support h i
  exact (section_tail j.normal j.eps _ _ _).mp ⟨cnfVal F s,rfl⟩

theorem Proper.no_diag (h : Jumps T F) (u : Proper F i a b s) :
    Diag (a.val F) (stage F i) (headVal F i a b s) ≠ headVal F i a b s := by
  intro v
  have j := support h i
  have l := (sectionAfter_cmp_of_diag j.normal j.eps (head_data h i a b s).1 v
    (b := b.val F) (c := cnfVal F s)).2.2 u.coeff
  exact (lt_irrefl _) (l.1 u.last : headVal F i a b s < headVal F i a b s)

theorem Proper.no_higher (h : Jumps T F) (u : Proper F i a b s) (l : i < j)
    (e : headVal F i a b s = headVal F j a' b' t) : False := by
  have r := support h j
  have w := (head_data h j a' b' t).2
  have f : stage F j (headVal F j a' b' t) = headVal F j a' b' t :=
    base_fix_of_sec (a'.val F) r.normal (r.eps.pos 0) (b'.val_pos h) w
  have m : headVal F i a b s ∈ Set.range (stage F j) := ⟨_,f.trans e.symm⟩
  exact u.no_diag h ((stage_large_mem h l m).2 _ (head_data h i a b s).1)

theorem Proper.no_right (h : Jumps T F) (u : Proper F i a b s) (l : a.val F < a'.val F)
    (e : headVal F i a b s = headVal F i a' b' t) : False := by
  have r := support h i
  have w := (head_data h i a' b' t).2
  have y := sec_fix (a'.val F) r.normal (r.eps.pos 0) (b'.val_pos h) w
  rw [sec_zero_coef] at y
  apply u.no_diag h
  rw [e]
  exact y.2 _ l

theorem Proper.no_larger_coeff (h : Jumps T F) (u : Proper F i a b s)
    (r : a.val F = a'.val F) (l : b.val F < b'.val F)
    (e : headVal F i a b s = headVal F i a' b' t) : False := by
  have j := support h i
  have v := head_data h i a' b' t
  have fix : level (a.val F) (stage F i) (b.val F) (headVal F i a b s) =
      headVal F i a b s := by
    rw [r,e]
    exact (sec_fix (a'.val F) j.normal (j.eps.pos 0) l v.2).1
  have q := sectionAfter_eq_self_of_sec_fix j.normal j.eps (head_data h i a b s).1 fix
  have lt := (section_normal j.normal j.eps (a.val F) (b.val F)).strictMono u.last
  exact (lt_irrefl _) (lt.trans_eq q : headVal F i a b s < headVal F i a b s)

theorem head_unique (h : Jumps T F) (u : Proper F i a b s) (v : Proper F j a' b' t)
    (e : headVal F i a b s = headVal F j a' b' t) :
    i = j ∧ a.val F = a'.val F ∧ b.val F = b'.val F ∧ cnfVal F s = cnfVal F t := by
  have ij : i = j := le_antisymm
    (le_of_not_gt fun l => v.no_higher h l e.symm) (le_of_not_gt fun l => u.no_higher h l e)
  subst j
  have r := le_antisymm (le_of_not_gt fun l => v.no_right h l e.symm)
    (le_of_not_gt fun l => u.no_right h l e)
  have w := le_antisymm (le_of_not_gt fun l => v.no_larger_coeff h r.symm l e.symm)
    (le_of_not_gt fun l => u.no_larger_coeff h r l e)
  refine ⟨rfl,r,w,?_⟩
  have j := support h i
  apply (section_normal j.normal j.eps (a'.val F) (b'.val F)).strictMono.injective
  simpa only [headVal,Expr.val,r,w] using e

#print axioms Proper.no_diag
#print axioms Proper.no_higher
#print axioms Proper.no_right
#print axioms Proper.no_larger_coeff
#print axioms head_unique

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
