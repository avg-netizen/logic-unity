import LogicUnity.CrossRepo.PointerCoverNormalUnique

/-!
# Detect and remove every equality with a proper subexpression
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

def leading : Cnf → Expr
  | (some a,_) :: _ => a
  | _ => .seed

theorem leading_clean (v : CleanSum F s) : Clean F (leading s) := by
  cases s with
  | nil => trivial
  | cons hd s =>
    obtain ⟨z,f⟩ := hd
    cases z
    · trivial
    exact v.1

theorem leading_wf (v : cnfSorted F s) : (leading s).WF F := by
  cases s with
  | nil => trivial
  | cons hd s =>
    obtain ⟨z,f⟩ := hd
    cases z
    · trivial
    exact v.1.1

theorem cmp_iff (h : Jumps T F) (l : u.WF F) (r : v.WF F) :
    cmpExpr u v = .eq ↔ u.val F = v.val F := by
  have m := cmpExpr_spec h l r
  cases e : cmpExpr u v <;> rw [e] at m
  · exact iff_of_false (by decide) (ne_of_lt m)
  · exact iff_of_true rfl m
  exact iff_of_false (by decide) (ne_of_gt m)

def collapse (i : ℕ) (a b : Expr) (s : Cnf) :=
  let w := Expr.move i a b s
  if cmpExpr w b = .eq then b
  else if cmpExpr w (leading s) = .eq then leading s
  else w

theorem proper_of_ne (h : Jumps T F) (m : (Expr.move i a b s).WF F)
    (v : headVal F i a b s ≠ b.val F) (w : headVal F i a b s ≠ (leading s).val F) :
    Proper F i a b s := by
  have j := support h i
  constructor
  · exact lt_of_le_of_ne (reach_coeff j.normal j.eps (head_data h i a b s).2) (Ne.symm v)
  have l : cnfVal F s ≤ headVal F i a b s :=
    (section_normal j.normal j.eps (a.val F) (b.val F)).strictMono.le_apply
  refine lt_of_le_of_ne l fun e => ?_
  have y : cnfSorted F s := m.2.2
  obtain ⟨u,z,k⟩ := singleton_only h y m e
  exact w (k.symm.trans (by rw [z,leading]))

theorem collapse_spec (h : Jumps T F) (i : ℕ)
    (l : Clean F a) (r : Clean F b) (u : CleanSum F s)
    (m : a.WF F) (n : b.WF F) (v : cnfSorted F s) :
    Clean F (collapse i a b s) ∧ (collapse i a b s).WF F ∧
      (collapse i a b s).val F = headVal F i a b s := by
  have t : (Expr.move i a b s).WF F := ⟨m,n,v⟩
  unfold collapse
  dsimp only
  split
  · rename_i e
    exact ⟨r,n,((cmp_iff h t n).mp e).symm⟩
  rename_i e
  split
  · rename_i y
    exact ⟨leading_clean u,leading_wf v,((cmp_iff h t (leading_wf v)).mp y).symm⟩
  rename_i y
  exact ⟨⟨proper_of_ne h t (mt (cmp_iff h t n).mpr e)
    (mt (cmp_iff h t (leading_wf v)).mpr y),l,r,u,v⟩,t,rfl⟩

#print axioms cmp_iff
#print axioms proper_of_ne
#print axioms collapse_spec

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
