import LogicUnity.CrossRepo.DotWilkenNonweakPhaseBadge
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenNonweakPhaseNormalize
open DotWilkenNonweakPhaseBadge
open DotWilkenNonweakPhaseGrid DotWilkenBridgeWideTailGeometry
open DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMarkedNativeCut (native_marked_carry_at_restart)
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
open DotWilkenBridgePolyPhase hiding phase
open DotWilkenBridgePolyRooms hiding crest Room
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeDisjointPacketExact
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePolyPhase (phase)
open RnKappaIndex RelativeKappaWallRecurrence
open DotWilkenBridgePolyDerivative
open DotWilkenBridgeFiniteGuardReflection
open DotWilkenAckermannFirstLocation DotWilkenAckermannEndpointRepaired
open DotWilkenTernaryTerminalComplete DotWilkenAckermannFirstComplete
open DotWilkenOrdinaryWeak (lowBlock)
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeNextCycleFull
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFiniteBranchWallsTracking
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeSecondTowerTheta (Ω)
open HeightThetaSvo hiding O
open Wilken2021W22Witness hiding A
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 5500000

open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)


open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open private first_coeff_mul_add_base from LogicUnity.CrossRepo.DotWilkenHeightCyclePower

open DotAnswerCoreWall (A rel1 admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenHeight (relative_cycle_wall_mul_nat relative_grid_restart_lh relative_cell_classifier)


open Ordinal Order OriginalProblems.Patterns
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open Alexander313.Carlson (coreBound)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows_le rows2_rows1)
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeSecondTower (G G_normal)
open DotWilkenBridgeFiniteCycleIteration (first_limit_ordinary_no_extras)
open DotWilkenBridgeFirstOrdinaryLimitFull
open DotWilkenBridgeCycleOrderCofinality (ExactCycle)
open DotWilkenBridgeLeastPureTail (Tail4 exact_power_tail_lower)
open DotWilkenBridgePureLimitTail (positive_residual_cannot_leave_cell grid_root_pure_limit_tail_gate)
open DotWilkenBridgePacketDescent (LocalIso subtract_min_root_local_iso)
open DotWilkenBridgeLimitRoofHead
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open Wilken2021 (IsEps one_lt_of_eps)
open DotWilkenBridgeLimitRoofNormalize (subtract_nongrid_full_local_iso)
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeVariableRoofGeometry (WeakBare weak_bare_lt weak_bare_row)

def FirstRowRoof (R : Rows) (x y e : O) : Prop :=
  x<y ∧ y≤e ∧ R 2 x y ∧ R 1 x e

theorem firstRowRoof_map {R : Rows} {x y e : O} {f : O→O}
    (H : FirstRowRoof R x y e) (L : LocalIso R x e f) :
    FirstRowRoof R (f x) (f y) (f e) := by
  obtain ⟨XY,YE,Y,E⟩ := H
  have XE := XY.le.trans YE
  exact ⟨(L x y le_rfl XE XY.le YE).1.2 XY,L.le XY.le YE le_rfl,
    (L x y le_rfl XE XY.le YE).2.2.2 Y,(L x e le_rfl XE XE le_rfl).2.1.2 E⟩

theorem normalize_first_row_roof {R : Rows} (hR : presents (·≤2) false R) :
    ∀ (e : O) {x y : O}, e<nativeChainIndex 1 → FirstRowRoof R x y e →
      ∃ a<nativeChainIndex 1, IsEps a ∧ ∃ d≤x,
      LocalIso R x e (·-d) ∧ x-d∈CompI R a ∧ kappaVal R a∣(x-d) ∧
      e-d≤e ∧ e-d≤lhVal a := by
  intro e
  induction e using Ordinal.lt_wf.induction with
  | h e IH =>
    intro x y B T
    have xY := T.1
    have xe := xY.trans_le T.2.1
    have eH := B
    have hA := nativeChainIndex_lt_A 1
    have hK := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
    have xC : x<coreBound := (xe.trans eH).trans (hK ▸ kappaVal_lt_coreBound hR hA)
    let a := kIndex x
    have aA := (kIndex_spec_of_lt_coreBound xC).1
    have C := (kIndex_eq_iff_mem_compI hR aA).1 (rfl : kIndex x=a)
    let k := kappaVal R a
    have ax : a≤x := (le_kappaVal hR aA).trans C.1
    have ab := ax.trans_lt (xe.trans B)
    have R0 := (laws hR).between (kappaVal_spec hR aA).2.1.1 C.1 C.2
    have eL := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans R0 T.2.2.2)
    have recurse (d : O) (D : d≤x) (Q : LocalIso R x e (·-d)) (F : e-d<e) :
        ∃ b<nativeChainIndex 1, IsEps b ∧ ∃ c≤x,
          LocalIso R x e (·-c) ∧ x-c∈CompI R b ∧ kappaVal R b∣(x-c) ∧
            e-c≤e ∧ e-c≤lhVal b := by
      obtain ⟨b,bB,EB,c,cx,Q',CX,GD,EL,LH⟩ := IH (e-d) F (F.trans B) (firstRowRoof_map (f:=fun t : O=>t-d) T Q)
      have l (p : O) (P : x≤p) : d+(p-d)=p := Ordinal.add_sub_cancel_of_le (D.trans P)
      have cd : d+c≤x := ((add_le_add_iff_left d).2 cx).trans_eq (l x le_rfl)
      have cc (p : O) (P : x≤p) : p-(d+c)=p-d-c := by
        have L := (add_le_add_iff_left d).1 ((l x le_rfl).trans_le (P.trans_eq (l p P).symm))
        have S := Ordinal.add_sub_cancel_of_le (cx.trans L)
        have J : d+c+(p-(d+c))=d+c+(p-d-c) := by
          rw [Ordinal.add_sub_cancel_of_le (cd.trans P),add_assoc,S,l p P]
        exact ((add_le_add_iff_left (d+c)).1 J.le).antisymm ((add_le_add_iff_left (d+c)).1 J.ge)
      refine ⟨b,bB,EB,d+c,cd,?_,?_,?_,?_,?_⟩
      · intro p q P PU U UU
        obtain ⟨F1,F2,F3⟩ := Q p q P PU U UU
        obtain ⟨Z1,Z2,Z3⟩ := Q' (p-d) (q-d) (Q.le le_rfl P PU) (Q.le P PU le_rfl)
          (Q.le le_rfl U UU) (Q.le U UU le_rfl)
        dsimp only
        rw [cc p P,cc q U]
        exact ⟨Z1.trans F1,Z2.trans F2,Z3.trans F3⟩
      · rwa [cc x le_rfl]
      · rwa [cc x le_rfl]
      · rw [cc e xe.le]; exact EL.trans F.le
      · rwa [cc e xe.le]
    by_cases E : IsEps a
    · by_cases GD : k∣x
      · refine ⟨a,ab,E,0,zero_le,?_,?_,?_,?_,?_⟩
        · intro p q _ _ _ _; simp
        · simpa only [Ordinal.sub_zero] using C
        · simpa only [Ordinal.sub_zero] using GD
        · simp only [Ordinal.sub_zero,le_refl]
        · simpa only [Ordinal.sub_zero] using eL
      · obtain ⟨D,L,Q⟩ := subtract_nongrid_full_local_iso hR aA E GD T.2.2.2
        exact recurse _ D.le Q (L.trans_le (C.1.trans xe.le))
    · have ap : 0<a := by
        by_contra! P
        have Z := nonpos_iff_eq_zero.1 P
        change e≤lhVal a at eL
        rw [Z,lhVal_zero] at eL
        exact xe.not_ge (eL.trans zero_le)
      obtain ⟨p,q,J,W⟩ := exists_add_opow_last a ap
      have qa : q<a := by
        have le := (Ordinal.right_le_opow q one_lt_omega0).trans W
        refine le.lt_of_ne fun T=>E ?_
        rw [←T]
        exact (W.trans_eq T.symm).antisymm (Ordinal.right_le_opow q one_lt_omega0)
      have Wall : lhVal a=k+lhVal q := by
        dsimp only [k]; rw [J]; exact lhVal_add_opow hR (J ▸ aA)
      have kx : k<x := C.1.lt_of_ne (fun Eq=>
        RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
          (Eq ▸ (kappaVal_spec hR aA).1) xY T.2.2.1)
      have L := subtract_min_root_local_iso (d:=e) hR (kappaVal_spec hR aA).1 kx
      have FD := Ordinal.add_sub_cancel_of_le (kx.le.trans xe.le)
      have FDL : e-k≤lhVal q :=
        (add_le_add_iff_left k).1 (FD.trans_le (eL.trans_eq Wall))
      exact recurse k kx.le L (FDL.trans_lt ((lhVal_lt_kappaVal_of_lt hR qa aA).trans (kx.trans xe)))


structure LowNormal (R : Rows) (x y e : O) where
  a : O
  shift : O
  ξ : O
  base_lt : a<e
  eps : IsEps a
  local_iso : LocalIso R x e (·-shift)
  endpoint : e-shift≤lhVal a
  start : nuVal R a ξ=x-shift
  admitted : ξ≤muVal R a

theorem normalize_low_marker {R : Rows} (hR : presents (·≤2) false R)
    {x y e : O} (B : e<nativeChainIndex 1) (P : FirstRowRoof R x y e) :
    Nonempty (LowNormal R x y e) := by
  obtain ⟨a,AH,E,k,DX,L,C,D,EL,EW⟩ := normalize_first_row_roof hR e B P
  have T := firstRowRoof_map (f:=fun t : O=>t-k) P L
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have aE := ((le_kappaVal hR aA).trans C.1).trans_lt
    (T.1.trans_le (T.2.1.trans EL))
  obtain ⟨i,I,BX⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 C
  have VV := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨BX,D⟩
  have YH : y-k<nativeChainIndex 1 := (T.2.1.trans EL).trans_lt B
  have V : nuVal R a i=x-k := (in_bar_lower BX).antisymm (le_of_not_gt fun X=>
    no_proper_three_chain_below_native_first_host hR YH X T.1 VV T.2.2.1)
  exact ⟨⟨a,k,i,aE,E,L,EW,V,I⟩⟩

#print axioms normalize_first_row_roof
#print axioms normalize_low_marker
end
end LogicUnity.CrossRepo.DotWilkenNonweakPhaseNormalize
