import LogicUnity.CrossRepo.WilkenIntervalSecondPlane
import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative

/-!
# Forcing the next diagonal by one additional carry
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
open RnTernaryVeblen (sec F tveb sec_normal sec_pos sec_succ_eq sec_one_eq_gamma
  tveb_eq_V sec_lt_phiOmega00 omega0_opow_tveb phiOmega00 phiOmega00_le_valueIndex_chain2)
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open DotWilkenBridgePolyPhase (phase scale phase_power)
open DotWilkenBridgePolyRooms (crest Room wall_of_room room_of_wall
  higher_room_succ_of_cofinal zero_room phase_crest_gate_exact)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open WilkenLocation (grid_of_cap)
open WilkenBridgeAllEpsBelowBHOWalls (below_BHO_repaired_global_wall_split)
open RnSerialCalibration (rows2_rows1)
open DotWilkenBridgeMarkedNativeCut (cutGrid native_marked_critical_triple)
open DotAnswerCoreWall (rel1)
open DotWilkenBridgeNativeCellFold (bar_bounds)

def climb (R : Rows) (P : Shape) : Shape :=
  fun c y => grow R P Tick c y ∧ R 2 c y

variable {R : Rows} (hR : presents (· ≤ 2) false R)
  {f : O → O} {P : Shape} {c y δ : O}

theorem Forces.climb_ex (H : Forces R f P) : Ex R (climb R P) :=
  (grow_ex H.branch_zero (tick R)).guard (by decide)

include hR

theorem Forces.climb_portable (H : Forces R f P) (B : Portable R P) :
    Portable R (climb R P) := by
  rintro c y ⟨q,r⟩ d J
  have l : c < y := by
    obtain ⟨⟨_,⟨⟨_,p,i⟩,_⟩,u,_⟩,_⟩ := q
    exact ((H.bound p).trans_lt i).trans u
  have g := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) l r
  exact ⟨portable_grow hR H.branch_zero (tick R) B (portable_tick R) q J,(J g.pos l.le le_rfl).2 r⟩

theorem climb_below (H : Forces R f P) (N : IsNormal f) (w : climb R P c y)
    (l : δ < cut R c) : Before R f c y δ := by
  obtain ⟨⟨⟨b,I,u,v⟩,_⟩,r⟩ := w
  have g := (H.bound I.1.choose_spec.1).trans_lt I.1.choose_spec.2
  have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) g I.2
  obtain ⟨Q,T,A⟩ := (repeated_iff L.pos).2 ((cut_limit R L).add_one_lt l)
  obtain ⟨z,k,q⟩ := T.ex.lift hR r A b u
  have W : Forces R (veblenWith f 0) P := by rw [veblenWith_zero]; exact H
  have S := W.grow hR N T
  rw [zero_add] at S
  have Z : grow R P Q c z :=
    ⟨⟨_,I,q,(laws hR).between v (T.bound q) k.le⟩,
      (laws hR).between (rows2_rows1 hR r) (g.le.trans (T.bound q)) k.le⟩
  exact ⟨z,k,_,S.lower N ((lt_add_one δ).le.trans (right_le_opow _ one_lt_omega0)),Z⟩

theorem Forces.diagonal (H : Forces R f P) (N : IsNormal f) (p : 0 < f 0) :
    Forces R (deriv (fun x => veblenWith f x 0)) (climb R P) := by
  have edge {c y} (w : climb R P c y) : c < y := by
    obtain ⟨⟨⟨_,⟨⟨_,h,i⟩,_⟩,u,_⟩,_⟩,_⟩ := w
    exact ((H.bound h).trans_lt i).trans u
  refine ⟨H.climb_ex,fun _ y w => ⟨⟨y,edge w,le_rfl,w.2⟩,w.1.2⟩,?_⟩
  intro c y w
  have L := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) (edge w) w.2
  have M := isNormal_veblenWith_zero N p
  apply (mem_range_deriv M).2
  refine le_antisymm ?_ (M.strictMono.id_le _)
  rw [M.apply_of_isSuccLimit (cut_limit R L)]
  refine Ordinal.iSup_le fun δ => ?_
  have B := before_fixed hR N (edge w) w.2 (climb_below hR H N w δ.2)
  exact ((isNormal_veblenWith N δ.val).monotone zero_le).trans_eq B

#print axioms Forces.climb_portable
#print axioms climb_below
#print axioms Forces.diagonal

end
end LogicUnity.CrossRepo.WilkenInterval
