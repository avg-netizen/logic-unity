import LogicUnity.CrossRepo.DotWilkenNonweakPhasePrefix
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenNonweakPhaseBaseline
open RnCarlsonRecurrence (smallInterval_recurrence)
open DotWilkenNonweakPhasePrefix
open DotWilkenHeight
open RelativeKappaWallRecurrence
open DotWilkenArbitraryBandCaps (logend_pos_of_limit)
open DotWilkenBridgePolyLimitPhase (relative_off_grid_limit_wall)
open DotWilkenBridgePolyPhase (exponent_lt_corridor)
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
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



theorem low_room_baseline {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} {n : ℕ} (H : LowHost n R δ a) :
    LowRoom n R a δ (lhVal (logend δ)) := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have La := (Wilken2021.logend_le_self δ).trans_lt D
  have LR := (lhVal_lt_kappaVal_of_lt hR La AA).trans_eq K
  refine ⟨LR,?_⟩
  rcases Q.lt_or_eq with S|S
  · exact (low_room_all_of_strict hR AH E D S LR).2
  obtain ⟨r,RA,W⟩ := low_grid_terminal_geometry hR AH E D S.symm
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨d,rfl⟩|L
  · rw [show logend (0:O)=0 by simp [logend],lhVal_zero,add_zero,W]
    exact le_self_add
  · rw [Order.succ_eq_add_one,finite_logend_add_one,lhVal_zero,add_zero]
    rw [W,Order.succ_eq_add_one]
    exact le_self_add
  let e := lowGridExp n a δ
  let v := nuVal R a (lowMode n a δ)
  let start := a*e
  have M : modeExp δ=δ := by rw [modeExp,if_neg (omega0_le_of_isSuccLimit L).not_gt]
  have E0 : e=lowExp a n+δ := by change lowExp a n+modeExp δ=_; rw [M]
  have El : IsSuccLimit e := E0.symm ▸ isSuccLimit_add _ L
  have Eω := low_exp_lt_omega E D n
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have Kp := (native_kappa_gt_one hR AA E).pos
  let f := fun g : Set.Iio e=>nuWidth R a ((ω:O)^g.val)/kappaVal R a
  have Eq (g : Set.Iio e) : f g=g.val+1 := by
    unfold f
    rw [width_of_folded_power hR AA E (g.2.trans Eω)
      (((isNormal_opow one_lt_omega0).strictMono g.2).trans_eq S),Ordinal.mul_div_cancel _ Kp.ne']
  have Sup : (⨆ g,f g)=e := by
    refine le_antisymm (Ordinal.iSup_le fun g=>(Eq g).trans_le (El.add_one_lt g.2).le) ?_
    apply le_of_forall_lt
    intro x H
    exact ((lt_add_one x).trans_eq (Eq ⟨x,H⟩).symm).trans_le (Ordinal.le_iSup f ⟨x,H⟩)
  have H0 := power_limit_grid_cut_exact hR AA E El.bot_lt Q
  have Cut : 0<start ∧ a∣start ∧ liftChart R a v start∈blockJBar R a (lowMode n a δ) ∧
      ∀ γ<e,v+nuWidth R a ((ω:O)^γ)≤liftChart R a v start := by
    change 0<a*(⨆ g,f g) ∧ _ at H0
    rw [Sup] at H0
    exact H0
  obtain ⟨b,B0,B1,_,_,Lo,Hi⟩ :=
    terminal_power_component_cell_at hR AA E S Cut.1
      (show liftChart R a (nuVal R a ((ω:O)^e)) start∈blockJBar R a ((ω:O)^e) from Cut.2.2.1)
      (show ∀ γ<e,nuVal R a ((ω:O)^e)+nuWidth R a ((ω:O)^γ)≤liftChart R a (nuVal R a ((ω:O)^e)) start from Cut.2.2.2)
  obtain ⟨Min,_,_,_⟩ := relative_off_grid_limit_wall E D (n+1) L
  have RT : relRoot a start=start := by
    have F := relRoot_reaches a start
    refine (DotAnswerCoreWall.rel1_le F).antisymm (le_of_not_gt fun L=>?_ )
    exact Min _ (by simpa only [start,E0,lowExp] using L)
      (by simpa only [start,E0,lowExp] using F)
  rw [RT] at B1
  have Raw := low_raw_tail E L.pos D n

  have Raw' : IsLh (rel1 a) start (start+logend δ) :=
    ⟨by change rel1 a start (start+logend δ); simpa only [start,E0] using Raw.1,fun _ J=>by
      change rel1 a start _ at J
      simpa only [start,E0] using Raw.2 (by simpa only [start,E0] using J)⟩
  have B2 : b=start+logend δ := B1.unique Raw'
  let p := lowCrest n R a δ
  let z := logend δ
  have Lp : p+kappaVal R z≤lhVal a := by
    change liftChart R a v b≤lhVal a at Lo
    rw [B2,show start=a*e from rfl,lift_mul_add La,K] at Lo
    exact Lo
  have Ba : p+kappaVal R z∈blockJBar R a (lowMode n a δ) := by
    unfold blockJBar
    rw [if_neg S.not_lt]
    exact ⟨le_self_add.trans le_self_add,Lp⟩
  have A : a∣p := dvd_add ((congrArg (fun j : O=>j∣v) K).mp V.2.1) (dvd_mul_right _ _)
  have Rt : R 1 (p+kappaVal R z) (p+lhVal z) := by
    obtain ⟨i,PI⟩ := A
    rw [PI]
    have P := logend_pos_of_limit L
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (P.trans_le (le_kappaVal hR (La.trans AA))) (kappaVal_le_lhVal hR (La.trans AA))
      (LR.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (La.trans AA)).2.1.1
  have X := (laws hR).between (kappaVal_spec hR AA).2.1.1 V.1.1 V.1.2
  exact (kappaVal_spec hR AA).2.1.2 ((laws hR).trans X
    ((laws hR).trans (bar_rowone hR a1 AA ai Q Ba) Rt))

#print axioms low_room_baseline
end
end LogicUnity.CrossRepo.DotWilkenNonweakPhaseBaseline
