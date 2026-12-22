import LogicUnity.CrossRepo.PointerCoverTypeOrderedSum

/-!
# The three tests at the first unequal coordinate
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

def Prior (i : ℕ) (a b : Expr) (j : ℕ) (a' b' : Expr) : Prop :=
  i < j ∨ i = j ∧ (a.val E < a'.val E ∨ a.val E = a'.val E ∧ b.val E < b'.val E)

def Below (a b : Expr) (s : Cnf) (x : K) :=
  a.val E < x ∧ b.val E < x ∧ cnfVal E s < x

def Fits (i : ℕ) (a b : Expr) (s : Cnf) (x : K) :=
  small i a < x ∧ small i b < x ∧ total i s < x

theorem Prior.fixes (v : Prior i a b j a' b')
    (w : Below a b s (headVal E j a' b' t)) :
    sectionAfter (stage E i) (a.val E) (b.val E) (headVal E j a' b' t) =
    headVal E j a' b' t := by
  have r := support epsilon_jump j
  have q := support epsilon_jump i
  have m := (head_data epsilon_jump j a' b' t).2
  have u (l : Diag (a.val E) (stage E i) (headVal E j a' b' t) = headVal E j a' b' t) :=
    ((sectionAfter_cmp_of_diag q.normal q.eps w.1 l
      (b := b.val E) (c := headVal E j a' b' t)).2.2 w.2.1).2.1 rfl
  rcases v with l|⟨rfl,l|⟨l,g⟩⟩
  · have f := base_fix_of_sec (a'.val E) r.normal (r.eps.pos 0) (b'.val_pos epsilon_jump) m
    exact u ((stage_large_mem epsilon_jump l ⟨_,f⟩).2 _ w.1)
  · have y := sec_fix (a'.val E) q.normal (q.eps.pos 0) (b'.val_pos epsilon_jump) m
    rw [sec_zero_coef] at y
    exact u (y.2 _ l)
  apply sectionAfter_eq_self_of_sec_fix q.normal q.eps w.1
  rw [l]
  exact (sec_fix (a'.val E) q.normal (q.eps.pos 0) g m).1

theorem prior_below (v : Prior i a b j a' b') (u : Proper E i a b s) :
    headVal E i a b s < headVal E j a' b' t ↔ Below a b s (headVal E j a' b' t) := by
  constructor
  · intro l
    exact ⟨(head_data epsilon_jump i a b s).1.trans l,u.coeff.trans l,u.last.trans l⟩
  intro l
  have q := support epsilon_jump i
  exact ((section_normal q.normal q.eps _ _).strictMono l.2.2).trans_eq (v.fixes l)

theorem Ready.parts (h : Ready k (.move i a b s)) :
    k ≤ i ∧ Ready i a ∧ Ready i b ∧ GoodSum i s ∧ Proper E i a b s := by
  obtain ⟨⟨l,p,q,w⟩,u,m,n,c,d⟩ := h
  exact ⟨l,⟨p,m⟩,⟨q,n⟩,⟨w,c,d⟩,u⟩

theorem below_iff (h : Preserves n) (l : Ready k (.move i a b s)) (r : Ready i v)
    (w : (Expr.move i a b s).wt + v.wt < n+1) :
    Below a b s (v.val E) ↔ Fits i a b s (small i v) := by
  rw [Expr.wt] at w
  obtain ⟨_,u,t,d,_⟩ := l.parts
  rw [Below,Fits,h i a v (by omega) u r,h i b v (by omega) t r,
    sum_expr h d r (by omega)]

#print axioms Prior.fixes
#print axioms prior_below
#print axioms Ready.parts
#print axioms below_iff

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
