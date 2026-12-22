import LogicUnity.CrossRepo.WilkenIntervalGrid

/-!
# Forcing all levels carried by a normal grid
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
open WilkenLocation (grid_of_cap)
open WilkenBridgeNonEpsilonReduction (below_BHO_exactWall_iff_eps below_BHO_kappa_eq_of_exactWall)
open WilkenBridgeAllEpsBelowBHOWalls (below_BHO_repaired_global_wall_split)
open DotWilkenBridgePhaseDerivative (phase_admitted_on_gamma_veblen
  strict_phase_at_normal_fixed next_phase_of_strict)
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_critical_triple)
open RnTernaryVeblen (phiOmega00 phiOmega00_le_valueIndex_chain2)
open Alexander313.Carlson (coreBound)
open RnKappaIndex (rows1_closed)
open RnSerialCalibration (rows2_rows1 rows_le rows_refl)
open R3FirstLaws (row_succ_respects)
open DotAnswerCoreWall (rel1 on_grid)
open DotWilkenBridgeNativeCellFold (bar_bounds)
open private rowTwo_trans dvd_of_add_lt_cancel from
  LogicUnity.CrossRepo.WilkenBridgeTransfiniteLastExpNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a m η t : O} {f : O → O}
include hR

theorem Grid.carried (D : Grid R a m η f) :
    ∀ j t : O, j < a → 0 < t → t ≤ η → (ω:O)^j ∣ t → R 1 (f t) (f t + lhVal j) := by
  intro j
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro t _ _ _ _
    rw [lhVal_zero,add_zero]
    exact rowOne_refl hR _
  | add_one j ih =>
    intro t l htp u hdvd
    have ht_lim : IsSuccLimit t := by
      have hω_dvd : (ω : O) ∣ t := by
        simpa only [opow_one] using
          dvd_trans (opow_dvd_opow_of_le (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one j)))) hdvd
      obtain ⟨q, hq⟩ := hω_dvd
      have hqp : 0 < q := by
        by_contra! hq0
        rw [nonpos_iff_eq_zero.1 hq0, mul_zero] at hq
        exact htp.ne' hq
      rw [hq]
      exact Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 hqp
    have g := (lt_add_one j).trans l
    have J := ih t g htp u (dvd_trans (opow_dvd_opow_of_le (lt_add_one j).le) hdvd)
    have L := D.reach hR u J
    have P := (native_kappa_gt_one hR D.answer D.eps).pos.trans_le (D.bounds hR u).1
    rw [lhVal_succ_eq hR (l.trans D.answer),← add_assoc]
    apply grid_succ hR D.answer D.eps D.adm P (D.edges _ u) (D.only _ u ht_lim)
      (lhVal_lt_kappaVal_of_lt hR g D.answer) J
    · intro x h
      obtain ⟨q,e,W⟩ := (D.normal.lt_iff_exists_lt ht_lim).1 h
      obtain ⟨d,Q,t',F⟩ := cofinal_opow_dvd htp hdvd q e
      exact ⟨f d,W.trans (D.normal.strictMono Q),D.space hR t' u g,D.edges _ (t'.le.trans u),
        ih d g (zero_le.trans_lt Q) (t'.le.trans u) F⟩
    · exact HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt
        (L.trans_lt (lhVal_lt_coreBound D.answer))
  | limit j L ih =>
    intro t l p u d
    exact D.limit hR u l L fun i h =>
      ih i h t (h.trans l) p u (dvd_trans (opow_dvd_opow_of_le h.le) d)

theorem Grid.last (D : Grid R a m η f) (g : t < a) (u : t ≤ η) :
    R 1 (f t) (f t + lhVal (logend t)) := by
  rcases (zero_le : 0 ≤ t).eq_or_lt with e|p
  · subst t
    rw [logend_zero,lhVal_zero,add_zero]
    exact rowOne_refl hR _
  exact D.carried hR _ _ ((logend_le_self _).trans_lt g) p u (opow_logend_dvd p.ne')

theorem Grid.force (D : Grid R a m η f) {h : O → O} (N : IsNormal h)
    {F : Shape} (H : Forces R h F) (B : Portable R F) (w : F (nuVal R a m) (f 0))
    (e : η < a) (G : ∀ z < a, Realized R z) (u : t ≤ η) :
    ∃ U, Forces R (veblenWith h t) U ∧ Portable R U ∧
      U (nuVal R a m) (f t + lhVal (logend t)) := by
  induction t using Ordinal.lt_wf.induction with
  | h t ih =>
    rcases (zero_le : 0 ≤ t).eq_or_lt with Y|p
    · subst t
      rw [logend_zero,lhVal_zero,add_zero,veblenWith_zero]
      exact ⟨_,H,B,w⟩
    let s := (lastSplit t).1
    have J : t = s + (ω:O)^logend t := by
      rw [opow_logend p.ne']
      exact (lastSplit_spec p.ne').1
    have l : s < t := (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq J.symm
    obtain ⟨P,T,A,q⟩ := ih _ l (l.le.trans u)
    have d := u.trans_lt e
    have v := (logend_le_self _).trans_lt d
    obtain ⟨Q,S,C,y⟩ := G _ v
    obtain ⟨r,X⟩ := D.dvd hR u
    have Z := C y (Shift.kcell hR D.eps D.answer r (lhVal_lt_kappaVal_of_lt hR v D.answer).le)
    rw [add_zero,← X] at Z
    have K := T.grow hR N S
    rw [← J] at K
    have W := D.last hR d u
    have M := D.edges _ u
    exact ⟨_,K,portable_grow hR T.branch_zero S A C,
      ⟨_,⟨⟨_,q,D.space hR l u ((logend_le_self s).trans_lt (l.trans d))⟩,M⟩,Z,W⟩,
      (laws hR).trans (rows2_rows1 hR M) W⟩

#print axioms Grid.carried
#print axioms Grid.last
#print axioms Grid.force

end
end LogicUnity.CrossRepo.WilkenInterval
