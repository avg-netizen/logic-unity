import LogicUnity.CrossRepo.WilkenIntervalRise

/-!
# Arbitrary-height patterns under finite Veblen functions
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open WilkenBridgeNestedForkGapMu (Ex.and forkPos_at_exact_power_block_explicit forkPos_shift)

set_option maxHeartbeats 750000

def Repeated (R : Rows) (x v : O) := ∃ P, Tall R v P ∧ Often P x

def Raises (R : Rows) (k : ℕ) :=
  ∀ ⦃v : O⦄ ⦃P⦄, Tall R v P → Tall R (veblen (k : O) v) (rise R k P)

variable {R : Rows} {k : ℕ} {x b v t : O} {P : Shape}

theorem Repeated.weaken (D : Repeated R x v) (h : t ≤ v) : Repeated R x t := by
  obtain ⟨P,T,A⟩ := D
  exact ⟨P,T.weaken h,A⟩

theorem Repeated.plus (D : Repeated R x v) (h : IsSuccLimit x) :
    Repeated R x (Order.succ v) := by
  obtain ⟨P,T,A⟩ := D
  rw [Order.succ_eq_add_one]
  exact ⟨_,T.join (tick R),A.plus_one h⟩

variable (hR : presents (· ≤ 2) false R)
include hR

theorem Repeated.iter (H : Raises R k) (F : ForkPos R k x b)
    (D : Repeated R x v) (m : ℕ) : Repeated R x ((veblen (k : O))^[m] v) := by
  induction m with
  | zero => exact D
  | succ m ih =>
    obtain ⟨P,T,A⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨_,H T,T.rise_often hR F A⟩

theorem Repeated.succ (H : Raises R k) (F : ForkPos R k x b)
    (D : Repeated R x (veblen ((k : O)+1) v)) (h : t < veblen ((k : O)+1) (Order.succ v)) :
    Repeated R x t := by
  have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
    (ForkPos.lt F) (ForkPos.rowTwo F)
  rw [veblen_add_one,deriv_succ,lt_nfp_iff] at h
  obtain ⟨m,g⟩ := h
  rw [← veblen_add_one] at g
  exact ((D.plus L).iter hR H F m).weaken g.le

theorem raises (k : ℕ) : Raises R k := by
  induction k with
  | zero =>
    intro v P T
    rw [Nat.cast_zero,veblen_zero_apply]
    exact T.opow hR
  | succ k H =>
    intro v
    induction v using Ordinal.lt_wf.induction with
    | h v ih =>
      intro P T
      refine certify (T.rise_ex _) (fun _ _ p => (T.rise_lt p).le) ?_
      rintro u y ⟨x,h,⟨b,F,p⟩,r⟩ β l
      rw [Nat.cast_succ] at l
      have D : Repeated R x β := by
        rcases veblen_succ_split (k : O) v β l with L|⟨s,B,V⟩
        · rw [veblen_add_one_zero_eq_iSup,Ordinal.lt_iSup_iff] at L
          obtain ⟨m,g⟩ := L
          have Z : Repeated R x 0 := ⟨_,flat R,often_flat _⟩
          exact (Z.iter hR H F m).weaken g.le
        obtain ⟨z,i,Q,S,q⟩ := T.pre p B
        have M : Repeated R x (veblen ((k : O)+1) s) := by
          rw [← Nat.cast_succ]
          exact ⟨_,ih _ B S,S.reflect hR r i ⟨_,F,q⟩⟩
        exact M.succ hR H F V
      obtain ⟨Q,S,A⟩ := D
      obtain ⟨z,g,q⟩ := A u h
      exact ⟨z,g.trans ((ForkPos.lt F).trans_le (T.bound p)),_,S,q⟩

theorem Tall.veblen (T : Tall R v P) (k : ℕ) :
    Tall R (Ordinal.veblen (k : O) v) (rise R k P) :=
  raises hR k T

#print axioms Repeated.succ
#print axioms raises
#print axioms Tall.veblen

end
end LogicUnity.CrossRepo.WilkenInterval
