import LogicUnity.CrossRepo.PointerCoverTypeMark

/-!
# Order reflection with absolute positions assigned to the raised heads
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

theorem mark_prior (h : marked.preserves 0 n) (g : Prior 0 a b j a' b')
    (l : Ready 0 (.move 0 a b s)) (r : Ready 0 (.move j a' b' t))
    (w : (Expr.move 0 a b s).wt + (Expr.move j a' b' t).wt < n+1) :
    headVal E 0 a b s < headVal E j a' b' t ↔
    mark (.move 0 a b s) < mark (.move j a' b' t) := by
  rw [prior_below g l.parts.2.2.2.2,mark_below h l r w,mark]
  refine ⟨?_,fun y => ⟨(node_parts ..).1.trans y,(node_parts ..).2.1.trans y,
    (node_parts ..).2.2.trans y⟩⟩
  intro f
  rw [Expr.wt,Expr.wt] at w
  rcases g with v|⟨rfl,v|⟨v,e⟩⟩
  · cases j with
    | zero => contradiction
    | succ j => exact node_gate (X := mark (.move (j+1) a' b' t)) ⟨_,rfl⟩ f.1 f.2.1 f.2.2
  · exact node_axis ((h a a' (by omega) l.parts.2.1 r.parts.2.1).mp v) f.2.1 f.2.2
  have eq := unique epsilon_jump l.parts.2.1.2 r.parts.2.1.2 v
  subst a'
  exact node_coeff ((h b b' (by omega) l.parts.2.2.1 r.parts.2.2.1).mp e) f.2.2

theorem mark_forward (h : marked.preserves 0 n) (l : Ready 0 u) (r : Ready 0 v)
    (w : u.wt + v.wt < n+1) (q : u.val E < v.val E) : mark u < mark v := by
  cases u <;> cases v
  · exact (lt_irrefl _ q).elim
  · exact mark_high ..
  · exact (lt_asymm q (seed_lt epsilon_jump ..)).elim
  rename_i i a b s j a' b' t
  by_cases d : i = 0 ∨ j = 0
  · rcases key_cases l r with x|x|⟨rfl,rfl,rfl⟩
    · have z : i = 0 := by rcases x with v|⟨v,_⟩ <;> omega
      subst i
      exact (mark_prior h x l r w).mp q
    · have z : j = 0 := by rcases x with v|⟨v,_⟩ <;> omega
      subst j
      by_contra! le
      have z := (node_parts (mark a') (mark b') (markedSum t))
      have m' : node (mark a') (mark b') (markedSum t) ≤ mark (.move i a b s) := le
      have y := (mark_below h r l (by omega)).mpr
        ⟨z.1.trans_le m',z.2.1.trans_le m',z.2.2.trans_le m'⟩
      exact lt_asymm q ((prior_below x r.parts.2.2.2.2).mpr y)
    have z : i = 0 := by omega
    subst i
    have y : cnfVal E s < cnfVal E t :=
      (section_normal epsilon_jump.normal epsilon_jump.eps (a.val E) (b.val E)).strictMono.lt_iff_lt.mp q
    rw [Expr.wt,Expr.wt] at w
    exact node_last (Score.sum_lt h l.parts.2.2.2.1 r.parts.2.2.2.1 (by omega) y)
  cases i <;> cases j
  all_goals first | exact mark_shift l r q | omega

theorem mark_order (n : ℕ) : marked.preserves 0 n := by
  induction n with
  | zero => exact fun _ _ w => (Nat.not_lt_zero _ w).elim
  | succ n ih =>
    intro u v w l r
    refine ⟨mark_forward ih l r w,fun q => ?_⟩
    rcases lt_trichotomy (u.val E) (v.val E) with y|y|y
    · exact y
    · have e := unique epsilon_jump l.2 r.2 y
      subst v
      exact (lt_irrefl _ q).elim
    exact (lt_asymm q (mark_forward ih r l (by omega) y)).elim

#print axioms mark_prior
#print axioms mark_forward
#print axioms mark_order

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
