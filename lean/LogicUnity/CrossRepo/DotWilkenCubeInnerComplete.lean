import LogicUnity.CrossRepo.DotWilkenCubeInnerExact
import LogicUnity.CrossRepo.DotWilkenQuaternaryIntervalComplete

/-! Full native and repaired comparison for every proper inner coordinate over the cube. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeInnerComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenCubeInnerGeometry DotWilkenCubeInnerRooms DotWilkenCubeInnerBadge DotWilkenCubeInnerForward
open DotWilkenCubeInnerExact
open DotWilkenQuaternaryCubeGeometry (CubeHost)
open DotWilkenQuaternaryCubeLocation (high_iff_cube_family high_iff_cube_host)
open DotWilkenQuaternaryCubeRank (cubeHost_high)
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal)
open DotWilkenQuaternaryIntervalRepair (cubePhase cubePhase_eq cubePhase_eps cubePhase_wall cubeMode cubeGrid)
open WilkenLocation (Agreement ExactWall grid_of_cap)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
noncomputable section
set_option maxHeartbeats 4800000

theorem cubePhase_fun (δ : O) : cubePhase δ=veblenWith cubeFamily δ :=
  funext (cubePhase_eq δ)

theorem cubePhase_normal (δ : O) : IsNormal (cubePhase δ) := by
  rw [cubePhase_fun]
  exact isNormal_veblenWith cube_family_normal δ

theorem cinner_host_iff_range {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (B : a≤nativeChainIndex 1) (D : δ<a) :
    CInnerHost R δ a ↔ a∈Set.range (cubePhase δ) := by
  refine ⟨?_,?_⟩
  · intro J
    rw [cubePhase_fun]
    apply cinner_arithmetic_forward hR (nativeChainIndex_lt_A 1) cube_family_normal ?_ δ a B J
    intro b B J
    have H : CubeHost R b := by
      refine ⟨B,J.2.2.1,?_⟩
      rw [←cube_mode_zero]
      exact J.2.2.2
    exact (high_iff_cube_family hR B).1 (cubeHost_high H)
  · rintro ⟨i,rfl⟩
    exact cubePhase_admitted hR B D

theorem cinner_native_exact {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : cubePhase δ i≤nativeChainIndex 1)
    (D : δ<cubePhase δ i) (I : i<cubePhase δ i) :
    let a := cubePhase δ i
    muVal R a=cubeMode a δ ∧ lhVal a=cubeCrest R a δ+lhVal (logend δ)+lhVal (logend i) := by
  let a := cubePhase δ i
  have H := cubePhase_admitted hR B D
  obtain ⟨T⟩ := all_cinner_markers hR (D.trans_le B |>.trans (nativeChainIndex_lt_A 1))
  exact exact_cinner_phase_at_proper_index hR T (cubePhase_normal δ) rfl I H
    (fun b L J=>(cinner_host_iff_range hR (L.le.trans B) J.1).1 J)
    (fun j D H=>cubePhase_admitted hR (H.trans B) D)

theorem cinner_agreement_iff_residuals {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : cubePhase δ i<nativeChainIndex 1)
    (D : δ<cubePhase δ i) (I : i<cubePhase δ i) :
    Agreement R (cubePhase δ i) ↔
      lhVal (logend δ)+lhVal (logend i)=
      (trackingPair [] (logend δ)).total+(trackingPair [] (logend i)).total := by
  let a := cubePhase δ i
  obtain ⟨Q,U⟩ := cinner_native_exact hR B.le D I
  obtain ⟨M,T⟩ := cubePhase_wall (B.trans_eq HeightChainUpper.host) D I
  have G := grid_of_cap hR B (cubePhase_eps δ i) (Q.trans M.symm)
  have V := G.2.2 (cubeMode a δ) Q.ge
  constructor
  · intro H
    have W := H.2.2.2
    rw [U,T,cubeCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total] at W
    exact add_left_cancel W
  · intro W
    refine ⟨G.1,G.2.1,G.2.2,?_⟩
    rw [U,T,cubeCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total,W]

theorem cinner_agreement_of_earlier {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (B : cubePhase δ i<nativeChainIndex 1)
    (D : δ<cubePhase δ i) (I : i<cubePhase δ i)
    (Earlier : ∀ b<cubePhase δ i,ExactWall b) : Agreement R (cubePhase δ i) :=
  (cinner_agreement_iff_residuals hR B D I).2
    (congrArg₂ (·+·) (Earlier _ ((logend_le_self _).trans_lt D)) (Earlier _ ((logend_le_self _).trans_lt I)))

#print axioms cinner_host_iff_range
#print axioms cinner_native_exact
#print axioms cinner_agreement_iff_residuals
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerComplete

