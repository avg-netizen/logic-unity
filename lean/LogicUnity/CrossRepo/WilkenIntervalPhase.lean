import LogicUnity.CrossRepo.WilkenIntervalTight
import LogicUnity.CrossRepo.DotWilkenBridgeArbitraryPhaseRooms
import LogicUnity.CrossRepo.DotWilkenBridgeGammaRooms

/-!
# Translating and increasing a residual wall at a moving power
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
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open DotWilkenBridgeGammaRooms (gamma_epsilon gamma_admits_first_omega_phase)
open DotWilkenBridgeHigherPhaseBar (phase)
open DotWilkenBridgeArbitraryPhaseRooms (crest Room wall_of_room room_of_wall
  higher_room_succ_of_cofinal zero_room phase_crest_gate_exact)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

structure Phase (R : Rows) (a η : O) : Prop where
  sector : a ≤ nativeChainIndex 1
  eps : IsEps a
  pos : 0 < η
  small : η < a
  adm : phase a η ≤ muVal R a

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η j : O}

theorem Phase.answer (D : Phase R a η) : a < A :=
  D.sector.trans_lt (nativeChainIndex_lt_A 1)

theorem Phase.ap (D : Phase R a η) : 0 < a := D.pos.trans D.small

include hR

theorem Phase.k (D : Phase R a η) : kappaVal R a = a :=
  kappa_fixed_of_eps_le_nativeChainIndex_one hR D.sector D.eps

theorem Phase.base (D : Phase R a η) : crest R a η ≤ lhVal a := by
  simpa only [add_zero] using wall_of_room hR D.answer D.eps D.adm
    (zero_room hR D.answer D.eps D.pos D.small D.adm)

theorem Phase.root (D : Phase R a η) :
    kappaVal R a ≤ nuVal R a (phase a η) ∧
    kappaVal R a ∣ nuVal R a (phase a η) ∧
    R 1 (nuVal R a (phase a η)) (lhVal a) := by
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  have V := nuVal_mem_nuSet hR p D.answer i D.adm
  exact ⟨V.1.1,V.2.1,(isLh_rowOne_eq_lhVal_of_dvd_min2 hR p D.answer i V.1 V.2.1 V.2.2).1⟩

theorem Phase.translate (D : Phase R a η) (l : j < a) :
    Shift R (crest R a η) (lhVal j) := by
  obtain ⟨q,H⟩ := dvd_add (D.root hR).2.1 (dvd_mul_right (kappaVal R a) (a+η))
  rw [crest,H]
  exact Shift.kcell hR D.eps D.answer q (lhVal_lt_kappaVal_of_lt hR l D.answer).le

theorem Phase.step (D : Phase R a η) (l : j+1 < a)
    (V : crest R a η + lhVal j ≤ lhVal a)
    (C : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Phase R b η ∧ j < b ∧
      crest R b η + lhVal j ≤ lhVal b) :
    crest R a η + lhVal (j+1) ≤ lhVal a := by
  rw [lhVal_succ_eq hR (l.trans D.answer)]
  have H := room_of_wall hR D.answer D.eps D.small D.adm
    (lhVal_lt_kappaVal_of_lt hR ((lt_add_one j).trans l) D.answer) V
  apply wall_of_room hR D.answer D.eps D.adm
  apply higher_room_succ_of_cofinal hR D.answer D.eps D.pos D.small (D.k hR) D.adm H
  intro z g
  obtain ⟨b,u,v,B,h,J⟩ := C z g
  exact ⟨b,u,v,B.eps,B.adm,room_of_wall hR B.answer B.eps B.small B.adm
    (lhVal_lt_kappaVal_of_lt hR h B.answer) J⟩

theorem Phase.limit (D : Phase R a η) (l : j < a) (L : IsSuccLimit j)
    (G : ∀ i < j, crest R a η + lhVal i ≤ lhVal a) :
    crest R a η + lhVal j ≤ lhVal a := by
  have h := l.trans D.answer
  have reach : crest R a η + kappaVal R j ≤ lhVal a := by
    by_contra! g
    let y := lhVal a - crest R a η
    have E : crest R a η + y = lhVal a := Ordinal.add_sub_cancel_of_le (D.base hR)
    have U := (add_lt_add_iff_left _).1 (E.trans_lt g)
    have I := (lt_kappaVal_iff_kIndex_lt hR h).1 U
    have K := L.add_one_lt I
    have M := (kIndex_eq_iff_mem_compI hR (I.trans h)).1 rfl
    have Y : y < lhVal (kIndex y + 1) := by
      rw [lhVal_succ_eq hR (K.trans h)]
      exact Order.lt_add_one_iff.2 M.2
    exact ((add_lt_add_iff_left (crest R a η)).2 Y).not_ge ((G _ K).trans_eq E.symm)
  have Z := D.translate hR l
  have J := (Z (L.pos.trans_le (le_kappaVal hR h)) (kappaVal_le_lhVal hR h) le_rfl).1
    (kappaVal_spec hR h).2.1.1
  have A := kappaVal_spec hR D.answer
  have F := (laws hR).between A.2.1.1 ((D.root hR).1.trans (le_self_add.trans le_self_add)) reach
  exact A.2.1.2 ((laws hR).trans F J)

#print axioms Phase.root
#print axioms Phase.translate
#print axioms Phase.step
#print axioms Phase.limit

end
end LogicUnity.CrossRepo.WilkenInterval
