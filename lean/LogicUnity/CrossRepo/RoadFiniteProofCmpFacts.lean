import LogicUnity.CrossRepo.PointerCoverNormalOrder

/-!
# FINITE PROOF, comparator facts through ranks

Obligations 6 and 7 of the rank-free plan, for all terms. The proofs here go THROUGH ordinal
ranks (`cmpExpr_spec`, `cmpFuel_correct`, `Mixed.toExpr_spec`, `Four.base`): they show that the
two statements are true for every term, so no enumeration can refute them. They are not
rank-free proofs.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Cmp

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.BOPath.Above.Product

/-- Obligation 7: raising every stage tag by one does not decrease, in the comparator. -/
theorem stage_step (t : Mixed) (n : ℕ) :
    cmpExpr (t.toExpr n) (t.toExpr (n+1)) ≠ .gt := by
  have g := epsilon_jump
  obtain ⟨a, b⟩ := t.toExpr_spec g n
  obtain ⟨c, d⟩ := t.toExpr_spec g (n+1)
  have m := cmpExpr_spec g a c
  intro h
  rw [h, b, d] at m
  have j := support g n
  have le : t.rank (stage (fun x : K => ε_ x) n) ≤ t.rank (stage (fun x : K => ε_ x) (n+1)) := by
    rw [stage_succ]
    exact Four.base j j.large (large_above j) t.shape
  exact (not_lt_of_ge le) m

/-- Obligation 6 (cross-sort): the exponent of a product by a power, read as a sum in which
every letter counts one, is not above the product when the base script is live. -/
theorem exponent_below (d : ℕ) (kids : Fin d → Mixed) (n : ℕ) (s t : Script)
    (l : s.live = true) (k : ℕ)
    (fuel : cnfWt (scriptToCnf 0 Fin.elim0 t) +
      cnfWt (cnfMulPow (scriptToCnf d (fun i => (kids i).toExpr n) s) (cnf t)) < k) :
    cmpCnfFuel k (scriptToCnf 0 Fin.elim0 t)
      (cnfMulPow (scriptToCnf d (fun i => (kids i).toExpr n) s) (cnf t)) ≠ .gt := by
  have g := epsilon_jump
  obtain ⟨a, b⟩ := scriptToCnf_spec g 0 Fin.elim0 (fun i => i.elim0) t
  obtain ⟨c, e⟩ := scriptToCnf_spec g d (fun i => (kids i).toExpr n)
    (fun i => ((kids i).toExpr_spec g n).1) s
  obtain ⟨p, q⟩ := cnfMulPow_spec c (cnf t)
  have m := (cmpFuel_correct g k).2.2 _ _ a p fuel
  intro h
  rw [h, b, q, e, cnf_exact] at m
  have one : rates 0 (fun i => if h : i < 0 then (Fin.elim0 ⟨i, h⟩ : Expr).val (fun x : K => ε_ x) else 0) =
      fun _ => (1 : K) := by
    funext i
    simp [rates]
  rw [one, eval_one] at m
  have pos : (1 : K) ≤ eval (rates d (fun i => if h : i < d then
      ((kids ⟨i, h⟩).toExpr n).val (fun x => ε_ x) else 0)) s := by
    apply Order.one_le_iff_pos.mpr
    apply grows _ s l
    intro i
    unfold rates
    split_ifs with w
    · simp only [dif_pos w]
      exact Expr.val_pos g _
    · exact zero_lt_one
  have le : t.size ≤ eval (rates d (fun i => if h : i < d then
      ((kids ⟨i, h⟩).toExpr n).val (fun x => ε_ x) else 0)) s * (ω : K) ^ t.size :=
    (right_le_opow _ one_lt_omega0).trans (le_mul_of_one_le_left' pos)
  exact (not_lt_of_ge le) m

#print axioms stage_step
#print axioms exponent_below

end LogicUnity.CrossRepo.RoadFiniteProof.Cmp
