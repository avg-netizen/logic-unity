import LogicUnity.CrossRepo.LineagesCycles

/-!
# Cofinal block cuts and copying between two rooted tails
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

open private universalStar universalStar_scope universalStar_eval
  from Proofs.N61.PureExtendedLimitRows

theorem Cycle.limit_cut (J : Cycle R b) : Cut R (restartLimit b) := by
  intro x l e
  obtain ⟨n,p⟩ := finite_block_above l
  exact J.blocked n x p (rowOne_between J.H (by decide) p.le (block_below_restart_limit _ _).le e)

/-- The no-star sentence of N61 PureExtendedLimitRows only needs cofinal cuts. -/
theorem Cycle.limit_stop (J : Cycle R b) {T : Ord} (ht : restartLimit b<T) :
    ¬ R 2 (restartLimit b) T := by
  intro he
  have reach := presented_row_down J.H (by decide : 1≤3) (by decide : 2≤3) (by decide : 1≤2) he
  let L := restartLimit b
  let v : ℕ → Ord := fun _ => 0
  have upper : sigma R (· ≤ 3) false T universalStar [1,1] v := by
    apply sigma_two.mpr
    refine ⟨fun _ => L,fun _ => ht,?_⟩
    intro y hy
    have hy' : (fun _ : Fin 1 => y 0) = y := by funext i; exact congrArg y (Subsingleton.elim 0 i)
    rw [← hy']
    apply (universalStar_eval R L (y 0)).2
    intro hL
    exact rowOne_between J.H (by decide) hL (hy 0).le reach
  have lower := ((J.H.2 2 (by decide) (by decide) L T).mp he).2
    [1,1] (by simp) 0 universalStar universalStar_scope v (fun i hi => False.elim (Nat.not_lt_zero i hi)) |>.mpr upper
  obtain ⟨x,hx,hl⟩ := sigma_two.mp lower
  obtain ⟨n,hn⟩ := finite_block_above (b := b) (hx 0)
  have hFalse : ¬ R 1 (x 0) (restartWidth b * (n : Ord)) :=
    J.blocked n _ hn
  have hC := hl (fun _ => restartWidth b * (n : Ord)) (fun _ => block_below_restart_limit b n)
  have hx' : (fun _ : Fin 1 => x 0) = x := by funext i; exact congrArg x (Subsingleton.elim 0 i)
  rw [← hx'] at hC
  exact hFalse ((universalStar_eval R _ _).1 hC hn.le)


theorem Star.to_star (D : Star R L (L+d)) (H : presents (· ≤ 3) false R)
    (B : Star R q u) (r : q+d ≤ u)
    (s : x < d) (t : y < d) (i : 1 ≤ k) (j : k ≤ 3) :
    R k (L+x) (L+y) ↔ R k (q+x) (q+y) := by
  have l := ((isNormal_add_right q).strictMono t).trans_le r
  rcases eq_or_lt_of_le (zero_le : 0 ≤ y) with e|p
  · subst y
    rw [add_zero,add_zero]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with e|h
    · subst x
      rw [add_zero,add_zero]
      exact iff_of_true (row_reflexive H i j _) (row_reflexive H i j _)
    exact iff_of_false (fun e => (lt_add_of_pos_right L h).not_ge (presented_row_le H j e))
      (fun e => (lt_add_of_pos_right q h).not_ge (presented_row_le H j e))
  rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with e|h
  · subst x
    rw [add_zero,add_zero]
    exact (D.edge H i j (lt_add_of_pos_right L p) ((isNormal_add_right L).strictMono t)).trans
      (B.edge H i j (lt_add_of_pos_right q p) l).symm
  have v : Order.succ L + (y-1) ≤ L+d :=
    (one_offset p L).le.trans ((isNormal_add_right _).monotone t.le)
  have w : Order.succ q + (y-1) ≤ u := (one_offset p q).le.trans l.le
  rw [← one_offset h L,← one_offset p L,← one_offset h q,← one_offset p q]
  exact (shift_flat H le_rfl (D.flat H v) _ le_rfl k j _).trans
    (shift_flat H le_rfl (B.flat H w) _ le_rfl k j _).symm

#print axioms Cycle.limit_cut
#print axioms Cycle.limit_stop
#print axioms Star.to_star

end
end LogicUnity.CrossRepo.Lineages
