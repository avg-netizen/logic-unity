import LogicUnity.CrossRepo.LineagesDonor

/-!
# A constant first-row root transfers every sign, including proper higher edges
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

theorem one_before_width (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    1 + restartWidth b = restartWidth b :=
  le_antisymm ((add_le_add_left (show 1 ≤ Order.succ coreBound from
    by rw [Order.succ_eq_add_one]; exact le_add_self) _).trans_eq (donor_end H A)) le_add_self

theorem one_offset (p : 0 < y) (x : Ord) : Order.succ x + (y-1) = x+y := by
  rw [Order.succ_eq_add_one,add_assoc,Ordinal.add_sub_cancel_of_le (show 1 ≤ y from
    by simpa only [Order.succ_eq_add_one,zero_add] using Order.succ_le_iff.mpr p)]

theorem Star.move (D : Star R L (L+d)) (H : presents (· ≤ 3) false R)
    (A : FirstStrictPair R 3 a b) (r : d ≤ restartWidth b)
    (s : x < d) (t : y < d) (i : 1 ≤ k) (j : k ≤ 3) :
    R k (L+x) (L+y) ↔ R k (coreBound+x) (coreBound+y) := by
  have u : coreBound+y < Order.succ b :=
    ((isNormal_add_right coreBound).strictMono (t.trans_le r)).trans_le
      ((add_le_add_left (Order.le_succ _) _).trans_eq (donor_end H A))
  rcases eq_or_lt_of_le (zero_le : 0 ≤ y) with e|p
  · subst y
    rw [add_zero,add_zero]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with e|q
    · subst x
      rw [add_zero,add_zero]
      exact iff_of_true (row_reflexive H i j _) (row_reflexive H i j _)
    exact iff_of_false (fun h => (lt_add_of_pos_right L q).not_ge (presented_row_le H j h))
      (fun h => (lt_add_of_pos_right coreBound q).not_ge (presented_row_le H j h))
  rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with e|q
  · subst x
    rw [add_zero,add_zero]
    exact (D.edge H i j (lt_add_of_pos_right L p) ((isNormal_add_right L).strictMono t)).trans
      ((core_star H A).edge H i j (lt_add_of_pos_right coreBound p) u).symm
  have v : Order.succ L + (y-1) ≤ L+d :=
    (one_offset p L).le.trans ((isNormal_add_right _).monotone t.le)
  rw [← one_offset q L,← one_offset p L,← one_offset q coreBound,← one_offset p coreBound]
  exact (shift_flat H le_rfl (D.flat H v) _ le_rfl k j _).trans
    (donor_shift H A _ ((Ordinal.sub_le_self _ _).trans (t.le.trans r)) k j _).symm

theorem Star.limit_of_below (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b)
    (V : ∀ y < d, R 1 (restartLimit b) (restartLimit b+y)) :
    Star R (restartLimit b) (restartLimit b+d) where
  cut _ l := no_positive_cross_restart_limit H A l le_rfl Nat.one_pos (by decide)
  reach y l t := by
    have e := Ordinal.add_sub_cancel_of_le l.le
    have v := V (y-restartLimit b) ((add_lt_add_iff_left (restartLimit b)).mp (by rwa [e]))
    rwa [e] at v
  stop _ l _ := restart_limit_no_strict_rowTwo H A l

#print axioms Star.move
#print axioms Star.limit_of_below

end
end LogicUnity.CrossRepo.Lineages
