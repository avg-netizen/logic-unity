import LogicUnity.CrossRepo.WilkenIntervalPortable

/-!
# Canonical realizations of Cantor sums and non-epsilon ordinals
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a v w y : O}

theorem realized_zero (R : Rows) : Realized R 0 :=
  ⟨_,flat R,portable_flat R,zero_le⟩

include hR

theorem Shift.minimal (m : Min1 (R 1) a) (y : O) : Shift R a y :=
  fun _ _ h l _ => ⟨(min1_shift_iff hR m h l).1.2,(min1_shift_iff hR m h l).2.2⟩

theorem Shift.wall (h : v < A) (y : O) : Shift R (lhVal v) y := by
  intro x z _ l _
  have J := (firstRecurrence_iso hR h (nat_lt_canonicalAnswer_two 1)
    (by simp)).2 x z l
  exact ⟨J.1.2,J.2.2⟩

theorem Shift.cell (ep : IsEps a) (ha : a < Γ₀) (q : O) (l : y ≤ a) :
    Shift R (a * q) y := by
  have B := all_eps_below_gamma0_bridge hR ha ep
  have ka := B.1.trans B.2.1
  obtain ⟨p,i⟩ := admissible_epsilon ep
  have J := smallInterval_recurrence hR p (ha.trans RnGammaZero.gamma0_lt_canonicalAnswer) i q
  rw [ka] at J
  intro u w g h b
  exact ⟨(J u w g h (b.trans l)).1.2,(J u w g h (b.trans l)).2.2⟩

theorem Realized.add (V : Realized R v) (W : Realized R w) (h : v + w < A) :
    Realized R (v + w) := by
  obtain ⟨P,T,B,p⟩ := V
  obtain ⟨Q,S,D,q⟩ := W
  have hv : v < A := le_self_add.trans_lt h
  have L := D q (Shift.wall hR hv _)
  rw [add_zero] at L
  refine ⟨_,T.join S,B.join D S,lhVal v,p,?_⟩
  rw [lhVal_add hv (le_add_self.trans_lt h)]
  exact L

theorem Realized.opow (V : Realized R v) (h : (ω : O)^v < A) :
    Realized R ((ω : O)^v) := by
  obtain ⟨P,T,B,p⟩ := V
  have K := kappaVal_spec hR h
  have J := B p (Shift.minimal hR K.1 _)
  rw [add_zero,← secondRecurrence_lhVal hR v h] at J
  exact ⟨_,T.opow hR,B.rise T 0,_,(opow_pos _ omega0_pos).trans_le (le_kappaVal hR h),J,K.2.1.1⟩

theorem realized_non_eps (h : a < A) (N : ¬IsEps a)
    (H : ∀ z < a, Realized R z) : Realized R a := by
  by_cases g : a = 0
  · rw [g]
    exact realized_zero _
  obtain ⟨v,w,E,l⟩ := exists_add_opow_last a (pos_iff_ne_zero.2 g)
  have vw : v < a := (lt_add_of_pos_right v (opow_pos w omega0_pos)).trans_eq E.symm
  have wa : w < a := ((right_le_opow w one_lt_omega0).trans l).lt_of_ne fun b =>
    N (by rw [← b] at l ⊢; exact l.antisymm (right_le_opow w one_lt_omega0))
  rw [E]
  exact (H v vw).add hR ((H w wa).opow hR (l.trans_lt h)) (E.symm.trans_lt h)

#print axioms Shift.cell
#print axioms Realized.add
#print axioms Realized.opow
#print axioms realized_non_eps

end
end LogicUnity.CrossRepo.WilkenInterval
