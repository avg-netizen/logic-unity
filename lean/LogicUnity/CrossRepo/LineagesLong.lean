import LogicUnity.CrossRepo.LineagesMarker

/-!
# Forcing the next enclosing root and its terminal point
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

theorem fan_shorten (H : presents (· ≤ 3) false R) (w : Fan R (n+1) z) :
    ∃ t < z, Fan R n t := by
  obtain ⟨x,y,v,l,u,e,p,r⟩ := w
  rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one] at p
  exact ⟨_,Order.succ_le_iff.mp p,x,y,v,l,u,e,le_rfl,
    rowOne_between H (by decide) ((l.trans u).le.trans le_self_add)
      (Order.succ_le_iff.mp p).le r⟩

theorem Cycle.past (J : Cycle R p) (B : ∀ t, Fan R n t → p ≤ t)
    (l : x < y) (u : y < v) (e : R 3 y v) (h : v + ((n+1 : ℕ) : Ord) ≤ z) (r : R 1 x z) :
    restartLimit p ≤ x := by
  by_contra! M
  obtain ⟨k,w,a,c⟩ := finite_block_contains M
  let t := restartWidth p * (k : Ord)
  have X : t ≤ x := le_self_add.trans_eq c.symm
  have Y := X.trans l.le
  have V := Y.trans u.le
  have Z := V.trans (le_self_add.trans h)
  have U : x < restartWidth p*((k+1 : ℕ) : Ord) :=
    c.trans_lt (((isNormal_add_right t).strictMono a).trans_eq (block_end _ _))
  have T : z < restartWidth p*((k+1 : ℕ) : Ord) := by
    by_contra! G
    exact J.blocked (k+1) x U (rowOne_between J.H (by decide) U.le G r)
  have I : Fan R (n+1) (z-t) := by
    refine ⟨x-t,y-t,v-t,?_,?_,?_,?_,?_⟩
    · apply (add_lt_add_iff_left t).mp
      rwa [Ordinal.add_sub_cancel_of_le X,Ordinal.add_sub_cancel_of_le Y]
    · apply (add_lt_add_iff_left t).mp
      rwa [Ordinal.add_sub_cancel_of_le Y,Ordinal.add_sub_cancel_of_le V]
    · apply (J.shift k 3 le_rfl _ _).mp
      change R 3 (t+(y-t)) (t+(v-t))
      rwa [Ordinal.add_sub_cancel_of_le Y,Ordinal.add_sub_cancel_of_le V]
    · apply (add_le_add_iff_left t).mp
      rwa [← add_assoc,Ordinal.add_sub_cancel_of_le V,Ordinal.add_sub_cancel_of_le Z]
    · apply (J.shift k 1 (by decide) _ _).mp
      change R 1 (t+(x-t)) (t+(z-t))
      rwa [Ordinal.add_sub_cancel_of_le X,Ordinal.add_sub_cancel_of_le Z]
  obtain ⟨f,m,g⟩ := fan_shorten J.H I
  have L : z-t < restartWidth p := (add_lt_add_iff_left t).mp (by
    rw [Ordinal.add_sub_cancel_of_le Z]; exact T.trans_eq (block_end _ _).symm)
  exact (Order.lt_succ_iff.mp L).not_gt ((B f g).trans_lt m)

def span (b : Ord) (n : ℕ) : Ord := b + (n : Ord)

theorem span_step (b : Ord) (n : ℕ) : span b (n+1) = Order.succ (span b n) := by
  rw [span,span,Nat.cast_succ,← add_assoc,Order.succ_eq_add_one]

theorem absorb_one (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    1 + b = b := by
  have h : 1 ≤ Order.succ coreBound := by rw [Order.succ_eq_add_one]; exact le_add_self
  exact le_antisymm ((add_le_add_left h _).trans_eq (absorb_core H A).2) le_add_self

theorem span_eq (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) (n : ℕ) (x : Ord) :
    Order.succ x + span b n = x + span b n := by
  rw [Order.succ_eq_add_one,add_assoc,span,← add_assoc 1,absorb_one H A]

theorem Star.through (D : Star R L (Order.succ (L + span b n)))
    (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    ∀ t ≤ span b n, ∀ k ≤ 3, ∀ u, R k (Order.succ L+u) (Order.succ L+t) ↔ R k u t :=
  shift_flat H le_rfl (D.flat H ((span_eq H A n L).le.trans (Order.le_succ _)))

theorem Star.witness (D : Star R L (Order.succ (L + span b n)))
    (H : presents (· ≤ 3) false R) (A : FirstStrictPair R 3 a b) :
    Fan R n (L + span b n) := by
  have B : b ≤ span b n := le_self_add
  have E : L < L + span b n :=
    lt_add_of_pos_right _ (((zero_le : 0 ≤ a).trans_lt A.1).trans_le B)
  exact ⟨L,Order.succ L+a,Order.succ L+b,(Order.lt_succ _).trans_le le_self_add,
    (isNormal_add_right _).strictMono A.1,(D.through H A b B 3 le_rfl a).mpr A.2.1,
    (add_assoc _ _ _).le.trans_eq (span_eq H A n L),D.reach _ E (Order.lt_succ _)⟩

#print axioms Cycle.past
#print axioms Star.through
#print axioms Star.witness

end
end LogicUnity.CrossRepo.Lineages
