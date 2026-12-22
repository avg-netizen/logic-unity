import LogicUnity.CrossRepo.LineagesFlat

/-!
# The first third-row pair absorbs a constant initial block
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

/-- A root reaching across a tail in just row one, with no incoming edges. -/
structure Star (R : Rows) (L u : Ord) : Prop where
  cut : ∀ x < L, ¬ R 1 x L
  reach : ∀ y, L < y → y < u → R 1 L y
  stop : ∀ y, L < y → y < u → ¬ R 2 L y

theorem Star.edge (D : Star R L u) (H : presents (· ≤ 3) false R)
    (i : 1 ≤ k) (j : k ≤ 3) (l : L < y) (r : y < u) :
    R k L y ↔ k = 1 := by
  constructor
  · intro h
    by_contra e
    exact D.stop _ l r (presented_row_down H (by decide) j (by omega : 2 ≤ k) h)
  · rintro rfl
    exact D.reach _ l r

theorem Star.flat (D : Star R L u) (H : presents (· ≤ 3) false R)
    (p : Order.succ L + b ≤ u) : Flat R 3 (Order.succ L) b := by
  intro k i j x hx y z l r m n
  rcases (Order.lt_succ_iff.mp hx).eq_or_lt with e|e
  · subst x
    exact (D.edge H i j (Order.succ_le_iff.mp l) (m.trans_le p)).trans
      (D.edge H i j (Order.succ_le_iff.mp r) (n.trans_le p)).symm
  exact iff_of_false (no_row_cross_at_pure_cut H (by decide) D.cut i j e
    ((Order.le_succ _).trans l))
    (no_row_cross_at_pure_cut H (by decide) D.cut i j e ((Order.le_succ _).trans r))

theorem core_star (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Star R coreBound (Order.succ b) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [coreBoundN_two_eq_coreBound] using
      no_entry (by decide : 1 ≤ 2) H (by decide)
  · intro y l r
    exact (signed_lower_agree_through_first H hQ A 1 (by decide) _ _ (Order.lt_succ_iff.mp r)).mpr
      (coreBound_rowOne_all hQ l.le)
  · intro y l r e
    have h := (signed_lower_agree_through_first H hQ A 2 le_rfl _ _ (Order.lt_succ_iff.mp r)).mp e
    have z : coreBound * ((1 : ℕ) : Ord) < y := by simpa using l
    exact coreBound_mul_nat_not_rowTwo hQ (by decide : 0 < 1) z (by simpa using h)

theorem absorb_core (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Order.succ coreBound + a = a ∧ Order.succ coreBound + b = b := by
  let t := Order.succ coreBound
  have s : t ≤ a := Order.succ_le_iff.mpr (R3CoreAgreement.coreBound_lt_third_source H A.1 A.2.1)
  have U := Ordinal.add_sub_cancel_of_le s
  have V := Ordinal.add_sub_cancel_of_le (s.trans A.1.le)
  have Y : a-t < b-t := (add_lt_add_iff_left t).mp (by rw [U,V]; exact A.1)
  have E := shift_flat H le_rfl ((core_star H A).flat H (V.le.trans (Order.le_succ _)))
    _ le_rfl 3 le_rfl (a-t)
  have T := A.2.2 _ _ Y (E.mp (by rw [U,V]; exact A.2.1))
  exact ⟨le_antisymm ((add_le_add_right T.1 t).trans_eq U) le_add_self,
    le_antisymm ((add_le_add_right T.2 t).trans_eq V) le_add_self⟩

theorem donor_end (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Order.succ coreBound + restartWidth b = restartWidth b := by
  change _ + Order.succ b = Order.succ b
  rw [Order.succ_eq_add_one b,← add_assoc,(absorb_core H A).2]

theorem donor_shift (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    ∀ y ≤ restartWidth b, ∀ j ≤ 3, ∀ x,
      R j (Order.succ coreBound+x) (Order.succ coreBound+y) ↔ R j x y :=
  shift_flat H le_rfl ((core_star H A).flat H (donor_end H A).le)

#print axioms core_star
#print axioms absorb_core
#print axioms donor_end
#print axioms donor_shift

end
end LogicUnity.CrossRepo.Lineages
