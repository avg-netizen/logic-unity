import LogicUnity.CrossRepo.DotWilkenBridgeWideSeedFamily

namespace LogicUnity.CrossRepo.DotWilkenBridgeWideOrdinarySeeds
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeGenericSeededRank
open DotWilkenBridgeSeedFamilyExtension DotWilkenBridgePromotedTail DotWilkenBridgePromotedRank
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit nextCheck_fixed)
open DotWilkenBridgeSecondTowerTheta (point point_eps)
open DotWilkenBridgeFirstSuccessorCycleExact (G_zero_eq_tau tau_le_any_earlier_exact_cycle)
open DotWilkenBridgeFirstOffBranchIsolated (early_restart_has_isolated_native_cycle_gap)
open DotWilkenBridgeCycleSignedCell
open DotWilkenBridgePureLimitTail
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence DotWilkenHeight
open RnKappaIndex (root root_mem root_le root_le_of laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root idxBelow_eq_root idxBelow_eq_valueIndex)
open RnCanonicalValueLimit (valueIndex)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.reflect Ex.lift)
open RnSerialCalibration (rows2_rows1)
open RnTernaryVeblen (phiOmega00 sec)
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeTailAtomLanguage (tail_head_dominates_old_terms)
open Wilken2021 (IsEps one_lt_of_eps)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)
open DotWilkenBridgeFirstSuccessorCycleExact (G_one_lt_point)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le)

open DotWilkenBridgeCappedSeedRank DotWilkenBridgeCappedCycleNoGap
open DotWilkenBridgeFiniteCycleIteration
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open private omega_point from LogicUnity.CrossRepo.DotWilkenBridgeFiniteCycleIteration
open private native_exact_at_ordinary_before_restart from LogicUnity.CrossRepo.DotWilkenBridgeCycleSeedIteration
open DotWilkenBridgeCappedSuccessorIteration (adjoin_preserves_capped_dominance)
open DotWilkenBridgeCycleSeedIteration (seed_at_initial_cycle)
open DotWilkenBridgeWideSeedFamily DotWilkenBridgeWideHeadCells
open DotWilkenBridgeOrdinaryGapSeeds DotWilkenBridgeTransfiniteOrdinaryAdvance
open DotWilkenBridgeAlignedRootedSeeds (Anchor)
open DotWilkenBridgeVariableRoofGeometry (weak_bare_lt)
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

theorem promote_wide_seed_at_next_ordinary_cycle {R : Rows}
    (hR : presents (·≤2) false R) {i : O} (S : WideSeed R (G i))
    (AH : G (i+1)<nativeChainIndex 1) : Nonempty (WideSeed R (G (i+1))) := by
  let a := G (i+1)
  let t := G i
  have ta : t<a := G_normal.strictMono (lt_add_one _)
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have E := G_eps (i+1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨c,C,Head⟩ := S.witness
  have CA : c<a := C.trans_lt ((lhVal_lt_kappaVal_of_lt hR ta aA).trans_eq K)
  have M := G_admits_limit hR (i+1) AH.le
  obtain ⟨ξ,I,y,z,e,L,LY,LZ,R1,R2,R3,B⟩ :=
    (unmarked_tail_limit_gate hR aA E).1 M
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have V := nuVal_mem_nuSet hR a1 aA ai I
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have Q := (mem_compI_iff_exists_blockJBar hR a1 aA ai).2 ⟨ξ,I,B⟩
  obtain ⟨j,J⟩ := V.2.1
  have row (x y : O) (X : 0<x) (XY : x≤y) (Y : y≤c) :
      (R 1 (v+x) (v+y) ↔ R 1 x y) ∧ (R 2 (v+x) (v+y) ↔ R 2 x y) := by
    change (R 1 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ _) ∧
      (R 2 (nuVal R a ξ+x) (nuVal R a ξ+y) ↔ _)
    rw [J]
    exact smallInterval_recurrence hR a1 aA ai j x y X XY ((Y.trans CA.le).trans_eq K.symm)
  have moved := S.transport R (v+·) 0 c (fun _ _ H=>(add_lt_add_iff_left _).2 H) row Head
  have moved' : S.lang.head R S.key v (v+c) := by
    change (leafAt S.lang S.key).head R v (v+c)
    simpa only [add_zero] using moved
  have yDv := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 R1).2
  obtain ⟨l,LY'⟩ := yDv
  have LV : j < l := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR aA E).pos).1
    (J.symm.trans_lt (L.trans_eq LY'))
  have va : v+a≤y := by
    have Q := ((isNormal_mul_right (native_kappa_gt_one hR aA E).pos).monotone
      (Order.add_one_le_of_lt LV)).trans_eq LY'.symm
    rw [mul_add_one,←J,K] at Q
    exact Q
  have ce : v+c<e := ((add_lt_add_iff_left _).2 CA).trans (va.trans_lt (LY.trans LZ))
  let P := promotedLeaf (leafAt S.lang S.key) (G (i+1)) (one_lt_of_eps E).pos
  have Dom : @LeafDomBelow (adjoin S.lang P) (nativeChainIndex 1) R := by
    letI : LeafSystem := S.lang
    exact adjoin_preserves_capped_dominance S.rank
      (fun _ _ _ H _ L=>promoted_head_dominates_old_language hR S.level H L)
  exact ⟨⟨adjoin S.lang P,none,rfl,Dom,promoted_tail_transports S.transport,
    e,Q.2,v,vp,⟨y,z,L,LY,LZ,R1,R2,R3⟩,v+c,moved',ce⟩⟩

theorem wide_seed_at_every_pre_restart_ordinary_position {R : Rows}
    (hR : presents (·≤2) false R) :
    ∀ i : O,i<point→Nonempty (WideSeed R (G i)) := by
  have PH : point<nativeChainIndex 1 := (first_strict_native_restart_eq_arithmetic hR).symm.trans_lt
    (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  intro i
  induction i using Ordinal.lt_wf.induction with
  | h i IH =>
    intro I
    rcases Ordinal.zero_or_succ_or_isSuccLimit i with Z|⟨j,rfl⟩|L
    · subst i
      obtain ⟨S⟩ := seed_at_initial_cycle hR
      exact ⟨⟨S.lang,S.key,S.level,(fun i u e _ H b B=>S.rank i u e H b B),S.transport,S.witness⟩⟩
    · have J := (Order.lt_succ j).trans I
      obtain ⟨S⟩ := IH j (Order.lt_succ j) J
      rw [Order.succ_eq_add_one] at I ⊢
      have AH := ((G_normal.strictMono I).trans_eq nextCheck_fixed).trans PH
      exact promote_wide_seed_at_next_ordinary_cycle hR S AH
    · obtain ⟨A⟩ := anchor_at_every_ordinary_limit hR i I (.inr L)
      have AH := (A.before.trans_eq (first_strict_native_restart_eq_arithmetic hR)).trans PH
      let index (j : i.ToType) : O := (Ordinal.ToType.mk.symm j).1
      have JL (j : i.ToType) : index j < i := (Ordinal.ToType.mk.symm j).2
      let F (j : i.ToType) := G (index j)
      let S (j : i.ToType) := Classical.choice (IH (index j) (JL j) ((JL j).trans I))
      have Cof (b : O) (B : b<G i) : ∃ j,b < F j := by
        rw [G_normal.apply_of_isSuccLimit L] at B
        obtain ⟨j,J⟩ := Ordinal.lt_iSup_iff.mp B
        exact ⟨Ordinal.ToType.mk j,by simpa only [F,index,Ordinal.ToType.mk.symm_apply_apply] using J⟩
      exact wide_seed_from_arbitrary_family hR AH (G_eps i) (wide_cells_for_ordinary_anchor hR A)
        A.ex (fun R x e T=>weak_bare_lt (A.bare R x e T)) A.moves
        (fun j=>G_normal.strictMono (JL j)) Cof S A.actual

#print axioms promote_wide_seed_at_next_ordinary_cycle
#print axioms wide_seed_at_every_pre_restart_ordinary_position
end
end LogicUnity.CrossRepo.DotWilkenBridgeWideOrdinarySeeds
