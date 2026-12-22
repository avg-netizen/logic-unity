import LogicUnity.CrossRepo.PointerCoverNormalCollapse

/-!
# Uniform normalization of the full mixed expression language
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
variable {z z' : Option Expr}

mutual
  def tidy : Expr → Expr
    | .seed => .seed
    | .move i a b s => collapse i (tidy a) (tidy b) (tidySum s)

  def tidySum : Cnf → Cnf
    | [] => []
    | (none,f)::s => (none,f)::tidySum s
    | (some a,f)::s => (some (tidy a),f)::tidySum s
end

def First (F : K → K) (s : Cnf) (x : K) :=
  ∀ z f t, s = (z,f)::t → optExp F z f ≤ x

theorem first_cons (F : K → K) (z : Option Expr) (f : NONote) (s : Cnf) (x : K) :
    First F ((z,f)::s) x ↔ optExp F z f ≤ x := by
  constructor
  · intro h; exact h _ _ _ rfl
  rintro h _ _ _ e
  cases e
  exact h

theorem first_tail (v : cnfSorted F ((z,f)::s)) : First F s (optExp F z f) := by
  rintro _ _ _ rfl
  exact cnfSorted_head_le v

theorem tidy_pair (h : Jumps T F) (k : ℕ) :
    (∀ u : Expr, u.wt < k → u.WF F →
      Clean F (tidy u) ∧ (tidy u).WF F ∧ (tidy u).val F = u.val F) ∧
    (∀ s : Cnf, cnfWt s < k → cnfSorted F s →
      CleanSum F (tidySum s) ∧ cnfSorted F (tidySum s) ∧ cnfVal F (tidySum s) = cnfVal F s ∧
      ∀ x, First F s x → First F (tidySum s) x) := by
  induction k with
  | zero => exact ⟨fun _ l => (Nat.not_lt_zero _ l).elim,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro u l a
      cases u with
      | seed => exact ⟨trivial,trivial,rfl⟩
      | move i x y t =>
        rw [Expr.wt] at l
        obtain ⟨r,f,w⟩ := a
        obtain ⟨m,j,e⟩ := p x (by omega) r
        obtain ⟨n,k,b⟩ := p y (by omega) f
        obtain ⟨s,d,c,_⟩ := q t (by omega) w
        obtain ⟨u,v,z⟩ := collapse_spec h i m n s j k d
        exact ⟨u,v,by rw [tidy,z,headVal,Expr.val,e,b,c,Expr.val]⟩
    intro s l a
    cases s with
    | nil => exact ⟨trivial,a,rfl,fun _ t => t⟩
    | cons hd s =>
      obtain ⟨z,f⟩ := hd
      have L : cnfWt s < k := by cases z <;> rw [cnfWt] at l <;> omega
      obtain ⟨u,b,c,d⟩ := q s L (cnfSorted_tail a)
      have fz := d _ (first_tail a)
      cases z with
      | none =>
        rw [tidySum]
        refine ⟨u,cnfSorted_cons trivial b fz,by rw [cnfVal,cnfVal,c],?_⟩
        intro x
        rw [first_cons,first_cons]
        exact id
      | some t =>
        rw [cnfWt] at l
        obtain ⟨r,w,e⟩ := p t (by omega) (cnfSorted_head_wf a)
        rw [tidySum]
        refine ⟨⟨r,u⟩,cnfSorted_cons w b ?_,by rw [cnfVal,cnfVal,c,e],?_⟩
        · simpa only [First,optExp,e] using (show First F _ _ from fz)
        intro x
        rw [first_cons,first_cons,optExp,optExp,e]
        exact id

theorem tidy_spec (h : Jumps T F) (l : u.WF F) :
    Clean F (tidy u) ∧ (tidy u).WF F ∧ (tidy u).val F = u.val F :=
  (tidy_pair h (u.wt+1)).1 _ (Nat.lt_succ_self _) l

#print axioms tidy_pair
#print axioms tidy_spec

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
