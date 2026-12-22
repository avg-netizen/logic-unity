import LogicUnity.CrossRepo.LineagesStar

/-!
# A whole third-row block above the restart limit

The finite gluing argument adapts N61 PureSignedClosedWidth. Instead of a diagonal
higher profile, it copies all three rows through the first proper third target.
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

theorem root_splice {R : Rows} (hR : presents (· ≤ 3) false R)
    {a b : Ord} (h : FirstStrictPair R 3 a b)
    (hd : d ≤ restartWidth b) (D : Star R (restartLimit b) (restartLimit b+d))
    (F : Finset Ord) (hF : ∀ x∈F, x<restartLimit b+d) :
    ∃ g : Ord→Ord, (∀ x∈F, g x<restartLimit b) ∧
      (∀ x, x<restartLimit b → g x=x) ∧
      (∀ x∈F, ∀ y∈F, x≤y ↔ g x≤g y) ∧
      ∀ k≤3, ∀ x∈F, ∀ y∈F, R k x y ↔ R k (g x) (g y) := by
  let L := restartLimit b
  let r := coreBound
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
    ((isNormal_add_right r).strictMono ((off x hx hX).trans_le hd)).trans_le
      ((add_le_add_left (Order.le_succ _) _).trans_eq (donor_end hR h))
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
    · exact (hR.1 _ _).trans ((hO x hx y hy).trans (hR.1 _ _).symm)
    by_cases hX : x<L <;> by_cases hY : y<L
    · rw [old _ hX,old _ hY]
    · have hy' := le_of_not_gt hY
      rw [old _ hX,new _ hy']
      exact iff_of_false (no_positive_cross_restart_limit hR h hX hy' hK hk)
        (no_positive_cross_block hR h n (ltCut _ hx hX) le_self_add hK hk)
    · have H := (hY.trans_le (le_of_not_gt hX)).not_ge
      exact iff_of_false (fun he => H (presented_row_le hR hk he))
        (fun he => H ((hO x hx y hy).2 (presented_row_le hR hk he)))
    · have hX' := le_of_not_gt hX
      have hY' := le_of_not_gt hY
      rw [new _ hX',new _ hY',first_third_repeat hR h n k hk]
      have H := D.move hR h hd (off x hx hX') (off y hy hY') hK hk
      rwa [shift _ hX',shift _ hY'] at H


def nextPoint (b : Ord) := restartLimit b + restartWidth b

theorem reach_offset (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (l : d ≤ restartWidth b) : R 1 (restartLimit b) (restartLimit b+d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    have D := Star.limit_of_below H A (d := d) (fun y s => ih y s (s.le.trans l))
    refine (rowOne_iff_finiteCopy H (by decide) _ _).mpr ⟨le_self_add,?_⟩
    intro F P
    obtain ⟨g,f,r,o,e⟩ := root_splice H A l D F P
    exact ⟨g,f,fun _ _ => r _,o,e,by simp⟩

theorem reach_next (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    R 1 (restartLimit b) (nextPoint b) := reach_offset H A le_rfl

theorem next_eq (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Order.succ (restartLimit b) + restartWidth b = nextPoint b := by
  rw [Order.succ_eq_add_one,add_assoc,one_before_width H A]; rfl

theorem restart_interior (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    ∀ y ≤ restartWidth b, ∀ j ≤ 3, ∀ x,
      R j (Order.succ (restartLimit b) + x) (Order.succ (restartLimit b) + y) ↔ R j x y := by
  have D := Star.limit_of_below H A (d := restartWidth b) (fun _ s => reach_offset H A s.le)
  exact shift_flat H le_rfl (D.flat H (next_eq H A).le)

theorem no_value_before_next (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (l : restartLimit b ≤ x) (v : x ∈ canonicalRange 3) : nextPoint b ≤ x := by
  by_contra! e
  exact canonical_hardWall_N (by decide : 1 ≤ 3) H ⟨_,v⟩ _ l _ e (reach_next H A)

#print axioms root_splice
#print axioms reach_next
#print axioms restart_interior
#print axioms no_value_before_next

end
end LogicUnity.CrossRepo.Lineages
