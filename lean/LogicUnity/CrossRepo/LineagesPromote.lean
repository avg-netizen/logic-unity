import LogicUnity.CrossRepo.LineagesCarry

/-!
# Carrying a full donor block to the limit of repetitions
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

theorem Cycle.splice (J : Cycle R b) (S : Star R q (restartWidth b))
    (hd : q+d ≤ restartWidth b) (D : Star R (restartLimit b) (restartLimit b+d))
    (F : Finset Ord) (hF : ∀ x∈F, x<restartLimit b+d) :
    ∃ g : Ord→Ord, (∀ x∈F, g x<restartLimit b) ∧
      (∀ x, x<restartLimit b → g x=x) ∧
      (∀ x∈F, ∀ y∈F, x≤y ↔ g x≤g y) ∧
      ∀ k≤3, ∀ x∈F, ∀ y∈F, R k x y ↔ R k (g x) (g y) := by
  let L := restartLimit b
  let r := q
  let p (x : Ord) := if x<L then x else 0
  have hP : F.sup p<L := (Finset.sup_lt_iff (restart_limit_pos b)).mpr (fun x _ => by
    unfold p
    split
    · assumption
    · exact restart_limit_pos b)
  obtain ⟨n,hn⟩ := finite_block_above hP
  let t := restartWidth b*(n : Ord)
  let g (x : Ord) : Ord := if x<L then x else t+(r+(x-L))
  have old (x : Ord) (hx : x<L) : g x=x := if_pos hx
  have new (x : Ord) (hx : L≤x) : g x=t+(r+(x-L)) := if_neg hx.not_gt
  have ltCut (x : Ord) (hx : x∈F) (hX : x<L) : x<t := by
    have hh := Finset.le_sup (f := p) hx
    have hX' : x≤F.sup p := by simpa only [p,if_pos hX] using hh
    exact hX'.trans_lt hn
  have shift (x : Ord) (hX : L≤x) : L+(x-L)=x := Ordinal.add_sub_cancel_of_le hX
  have off (x : Ord) (hx : x∈F) (hX : L≤x) : x-L<d :=
    (add_lt_add_iff_left L).mp (by rw [shift x hX]; exact hF x hx)
  have small (x : Ord) (hx : x∈F) (hX : L≤x) : r+(x-L)<restartWidth b :=
    ((isNormal_add_right r).strictMono (off x hx hX)).trans_le hd
  have hO (x : Ord) (hx : x∈F) (y : Ord) (hy : y∈F) : x≤y ↔ g x≤g y := by
    by_cases hX : x<L <;> by_cases hY : y<L
    · rw [old _ hX,old _ hY]
    · rw [old _ hX,new _ (le_of_not_gt hY)]
      exact iff_of_true (hX.le.trans (le_of_not_gt hY)) ((ltCut _ hx hX).le.trans le_self_add)
    · rw [new _ (le_of_not_gt hX),old _ hY]
      exact iff_of_false (hY.trans_le (le_of_not_gt hX)).not_ge
        ((ltCut _ hy hY).trans_le le_self_add).not_ge
    · rw [new _ (le_of_not_gt hX),new _ (le_of_not_gt hY),add_le_add_iff_left,add_le_add_iff_left]
      exact (show x≤y ↔ L+(x-L)≤L+(y-L) from by
        rw [shift _ (le_of_not_gt hX),shift _ (le_of_not_gt hY)]).trans (add_le_add_iff_left L)
  refine ⟨g,fun x hx => ?_,old,hO,?_⟩
  · by_cases hX : x<L
    · simpa only [old _ hX] using hX
    · have hX' := le_of_not_gt hX
      rw [new _ hX']
      have H := (isNormal_add_right t).strictMono (small _ hx hX')
      have E : t+restartWidth b=restartWidth b*((n+1 : ℕ) : Ord) := by simp only [t,Nat.cast_succ,mul_add,mul_one]
      exact (H.trans_eq E).trans (block_below_restart_limit b (n+1))
  · intro k hk x hx y hy
    rcases Nat.eq_zero_or_pos k with rfl|hK
    · exact (J.H.1 _ _).trans ((hO x hx y hy).trans (J.H.1 _ _).symm)
    by_cases hX : x<L <;> by_cases hY : y<L
    · rw [old _ hX,old _ hY]
    · have hy' := le_of_not_gt hY
      rw [old _ hX,new _ hy']
      exact iff_of_false (no_row_cross_at_pure_cut J.H (by decide) J.limit_cut hK hk hX hy')
        (no_row_cross_at_pure_cut J.H (by decide) (J.blocked n) hK hk (ltCut _ hx hX) le_self_add)
    · have H := (hY.trans_le (le_of_not_gt hX)).not_ge
      exact iff_of_false (fun he => H (presented_row_le J.H hk he))
        (fun he => H ((hO x hx y hy).2 (presented_row_le J.H hk he)))
    · have hX' := le_of_not_gt hX
      have hY' := le_of_not_gt hY
      rw [new _ hX',new _ hY']
      apply Iff.trans _ (J.shift n k hk _ _).symm
      have H := D.to_star J.H S hd (off x hx hX') (off y hy hY') hK hk
      rwa [shift _ hX',shift _ hY'] at H


theorem Cycle.root (J : Cycle R b) (S : Star R q (restartWidth b))
    (e : q + d ≤ restartWidth b) :
    R 1 (restartLimit b) (restartLimit b+d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have D : Star R (restartLimit b) (restartLimit b+d) := by
      refine ⟨J.limit_cut,?_,fun _ l _ => J.limit_stop l⟩
      intro y l u
      have v := Ordinal.add_sub_cancel_of_le l.le
      have z : y-restartLimit b < d := (add_lt_add_iff_left _).mp (v.trans_lt u)
      have r := ih _ z (((isNormal_add_right _).monotone z.le).trans e)
      rwa [v] at r
    refine (rowOne_iff_finiteCopy J.H (by decide) _ _).mpr ⟨le_self_add,?_⟩
    intro F P
    obtain ⟨g,f,r,o,u⟩ := J.splice S e D F P
    exact ⟨g,f,fun _ _ => r _,o,u,by simp⟩

theorem Cycle.star (J : Cycle R b) (S : Star R q (restartWidth b))
    (e : q + d ≤ restartWidth b) :
    Star R (restartLimit b) (Order.succ (restartLimit b+d)) :=
  ⟨J.limit_cut,fun _ l u => rowOne_between J.H (by decide) l.le
    (Order.lt_succ_iff.mp u) (J.root S e),fun _ l _ => J.limit_stop l⟩

#print axioms Cycle.splice
#print axioms Cycle.root
#print axioms Cycle.star

end
end LogicUnity.CrossRepo.Lineages
