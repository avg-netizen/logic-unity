import LogicUnity.CrossRepo.PointerCoverTypeOrigin

/-!
# Compressing only the bottom stage and indexing the raised values directly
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

mutual
  def mark : Expr → K
    | .seed => basePoint
    | .move 0 a b s => node (mark a) (mark b) (markedSum s)
    | .move (j+1) a b s => gate (origin (headVal E (j+1) a b s))

  def markedSum : Cnf → K
    | [] => 0
    | (none,f)::s => (ω:K)^f.repr + markedSum s
    | (some u,f)::s => (ω:K)^(mark u + f.repr) + markedSum s
end

theorem mark_eps (u : Expr) : Eps (mark u) := by
  cases u with
  | seed => exact basePoint_eps
  | move i a b s =>
    cases i
    · exact node_eps ..
    exact gate_eps ⟨_,rfl⟩

theorem mark_min (u : Expr) : basePoint ≤ mark u := by
  cases u with
  | seed => exact le_rfl
  | move i a b s =>
    cases i
    · exact (mark_min a).trans (node_parts ..).1.le
    exact (gate_high ⟨_,rfl⟩).le
termination_by u.wt
decreasing_by rw [Expr.wt]; omega

theorem mark_high (i : ℕ) (a b : Expr) (s : Cnf) : basePoint < mark (.move i a b s) := by
  cases i
  · exact (mark_min a).trans_lt (node_parts ..).1
  exact gate_high ⟨_,rfl⟩

def marked : Score := ⟨mark,markedSum,mark_eps,by rw [markedSum],fun _ _ _ => by rw [markedSum]⟩

theorem mark_shift (l : Ready 0 (.move (i+1) a b s)) (r : Ready 0 (.move (j+1) a' b' t))
    (q : headVal E (i+1) a b s < headVal E (j+1) a' b' t) :
    mark (.move (i+1) a b s) < mark (.move (j+1) a' b' t) :=
  gate_normal.strictMono (origin_strict
    (u := .move (i+1) a b s) (v := .move (j+1) a' b' t)
    ⟨Nat.succ_pos i,l.1.2⟩ ⟨Nat.succ_pos j,r.1.2⟩ (seed_lt epsilon_jump ..) q)

def MarkFits (a b : Expr) (s : Cnf) (x : K) :=
  mark a < x ∧ mark b < x ∧ markedSum s < x

theorem mark_below (h : marked.preserves 0 n) (l : Ready 0 (.move 0 a b s)) (r : Ready 0 v)
    (w : (Expr.move 0 a b s).wt + v.wt < n+1) :
    Below a b s (v.val E) ↔ MarkFits a b s (mark v) := by
  rw [Expr.wt] at w
  obtain ⟨_,u,t,d,_⟩ := l.parts
  rw [Below,h a v (by omega) u r,h b v (by omega) t r,Score.sum_expr h d r (by omega)]
  rfl

#print axioms mark_eps
#print axioms mark_min
#print axioms mark_shift
#print axioms mark_below

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
