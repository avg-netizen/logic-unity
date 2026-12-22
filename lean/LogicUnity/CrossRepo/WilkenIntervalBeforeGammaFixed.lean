import LogicUnity.CrossRepo.WilkenIntervalNativeGamma
import LogicUnity.CrossRepo.WilkenIntervalGammaRepair
import LogicUnity.CrossRepo.WilkenBridgeNonEpsilonReduction
import LogicUnity.CrossRepo.WilkenLocationInterior

/-!
# Full comparison below the first fixed point of Γ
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a γ t i b : O}

def CompleteBelow (R : Rows) (b : O) : Prop :=
  ∀ x < b, kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x ∧ (IsEps x → Agreement R x)

theorem CompleteBelow.through (C : CompleteBelow R b) (g : a < b) : CompleteThrough R a :=
  fun _ x => C _ (x.trans_lt g)

include hR

theorem assemble (H : b ≤ nativeChainIndex 1)
    (F : ∀ a < b, IsEps a → (∀ z < a, ExactWall z) → Agreement R a) :
    CompleteBelow R b := by
  have U := H.trans_eq HeightChainUpper.host
  have W : ∀ x < b, ExactWall x := by
    intro x
    induction x using Ordinal.lt_wf.induction with
    | h x ih =>
      intro g
      refine (below_BHO_exactWall_iff_eps hR (Order.add_one_le_of_lt (g.trans_le U))).2
        (fun a j E => ?_) x (lt_add_one _)
      have i := Order.lt_add_one_iff.1 j
      exact (F a (i.trans_lt g) E (fun z l => ih z (l.trans_le i)
        ((l.trans_le i).trans g))).2.2.2
  exact fun x g => ⟨below_BHO_kappa_eq_of_exactWall hR U W _ g,W x g,
    fun E => F x g E (fun _ i => W _ (i.trans g))⟩

theorem ordinary_agreement (B : a < nativeChainIndex 1) (E : IsEps a)
    (M : a ∉ Set.range Ordinal.gamma)
    (G : ∀ z < a, Realized R z) (W : ∀ z < a, ExactWall z) : Agreement R a := by
  obtain ⟨γ,g,p,t,l,rfl⟩ := binary_coordinates E M
  have X := B.trans_eq HeightChainUpper.host
  have D := terminal_sector hR p l g B.le G
  obtain ⟨U,V⟩ := binary_repaired p g l X
  have C := grid_of_cap hR B E (D.power.trans U.symm)
  have N := (below_BHO_repaired_global_wall_split X E).1
  have Y := W _ ((logend_le_self _).trans_lt g)
  have Z := W _ ((logend_le_self _).trans_lt l)
  refine ⟨C.1,C.2.1,C.2.2,?_⟩
  unfold ExactWall at Y Z
  rw [(D.result hR l).2,V,N,U,endSlot,slot,start,Y,Z]

theorem gamma_agreement (B : Ordinal.gamma i < nativeChainIndex 1) (l : i < Ordinal.gamma i)
    (G : ∀ z < Ordinal.gamma i, Realized R z) (W : ∀ z < Ordinal.gamma i, ExactWall z) :
    Agreement R (Ordinal.gamma i) := by
  obtain ⟨_,M,L⟩ := gamma_result hR B.le l G
  obtain ⟨U,V⟩ := gamma_repaired (B.trans_eq HeightChainUpper.host) l
  have C := grid_of_cap hR B (gamma_epsilon i) (M.trans U.symm)
  have J := C.2.2 _ M.ge
  have Z := W _ ((logend_le_self _).trans_lt l)
  refine ⟨C.1,C.2.1,C.2.2,?_⟩
  unfold ExactWall at Z
  rw [L,V,U,J,Z]

theorem before_gamma_fixed : CompleteBelow R firstGammaFixed := by
  refine assemble hR firstGammaFixed_le ?_
  intro a s E W
  have G : ∀ z < a, Realized R z := fun _ p => realized_before_gamma_fixed hR (p.trans s)
  have B := s.trans_le firstGammaFixed_le
  by_cases M : a ∈ Set.range Ordinal.gamma
  · obtain ⟨i,rfl⟩ := M
    exact gamma_agreement hR B (proper_gamma_index s) G W
  exact ordinary_agreement hR B E M G W

#print axioms assemble
#print axioms ordinary_agreement
#print axioms gamma_agreement
#print axioms before_gamma_fixed

end
end LogicUnity.CrossRepo.WilkenInterval
