import LogicUnity.CrossRepo.PointerCoverTypeKeys

/-!
# Factoring common base changes and comparing distinct heads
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

theorem lift_common (l : k ≤ i) (r : i ≤ j) (a b : Expr) (s : Cnf) :
    small k (.move j a b s) = liftBy (i-k) (small i (.move j a b s)) := by
  rw [small,small,liftBy,show j-k = (i-k)+(j-i) by omega,Function.iterate_add_apply]
  rfl

theorem small_here (a b : Expr) (s : Cnf) :
    small i (.move i a b s) = node (small i a) (small i b) (total i s) := by
  rw [small,Nat.sub_self];rfl

theorem prior_scale (h : Preserves n) (v : Prior i a b j a' b')
    (l : Ready k (.move i a b s)) (r : Ready k (.move j a' b' t))
    (w : (Expr.move i a b s).wt + (Expr.move j a' b' t).wt < n+1)
    (u : Fits i a b s (small i (.move j a' b' t))) :
    node (small i a) (small i b) (total i s) < small i (.move j a' b' t) := by
  rw [Expr.wt,Expr.wt] at w
  obtain ⟨_,p,q,_,_⟩ := l.parts
  obtain ⟨_,p',q',_,_⟩ := r.parts
  rcases v with e|⟨rfl,e|⟨e,f⟩⟩
  · have m : small i (.move j a' b' t) ∈ Set.range gate := by
      rw [small]
      exact lift_mem (by omega) _
    exact node_gate m u.1 u.2.1 u.2.2
  · rw [small_here] at u ⊢
    exact node_axis ((h i a a' (by omega) p p').mp e) u.2.1 u.2.2
  have eq := unique epsilon_jump p.2 p'.2 e
  subst a'
  rw [small_here] at u ⊢
  exact node_coeff ((h i b b' (by omega) q q').mp f) u.2.2

theorem prior_forward (h : Preserves n) (v : Prior i a b j a' b')
    (l : Ready k (.move i a b s)) (r : Ready k (.move j a' b' t))
    (w : (Expr.move i a b s).wt + (Expr.move j a' b' t).wt < n+1)
    (u : headVal E i a b s < headVal E j a' b' t) :
    small k (.move i a b s) < small k (.move j a' b' t) := by
  have e : i ≤ j := by rcases v with f|⟨f,_⟩ <;> omega
  have m : Ready i (.move j a' b' t) := ⟨⟨e,r.1.2⟩,r.2⟩
  have f := (below_iff h l m w).mp ((prior_below v l.parts.2.2.2.2).mp u)
  rw [lift_common l.parts.1 e a' b' t,lift_common l.parts.1 le_rfl a b s,small_here]
  exact lift_strict _ (prior_scale h v l r w f)

theorem prior_backward (h : Preserves n) (v : Prior i a b j a' b')
    (l : Ready k (.move i a b s)) (r : Ready k (.move j a' b' t))
    (w : (Expr.move i a b s).wt + (Expr.move j a' b' t).wt < n+1)
    (u : headVal E j a' b' t < headVal E i a b s) :
    small k (.move j a' b' t) < small k (.move i a b s) := by
  have e : i ≤ j := by rcases v with f|⟨f,_⟩ <;> omega
  have m : Ready i (.move j a' b' t) := ⟨⟨e,r.1.2⟩,r.2⟩
  have f := (prior_below v l.parts.2.2.2.2 (t := t)).trans (below_iff h l m w)
  rw [lift_common l.parts.1 e a' b' t,lift_common l.parts.1 le_rfl a b s,small_here]
  apply lift_strict
  by_contra! z
  have y := node_parts (small i a) (small i b) (total i s)
  exact lt_asymm u (f.mpr ⟨y.1.trans_le z,y.2.1.trans_le z,y.2.2.trans_le z⟩)

#print axioms lift_common
#print axioms prior_scale
#print axioms prior_forward
#print axioms prior_backward

end

end LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal.Calibration
