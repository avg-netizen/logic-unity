import LogicUnity.CrossRepo.DotWilkenSuccessorOuterPacket
import LogicUnity.CrossRepo.DotWilkenLimitInnerRank
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalWall
import LogicUnity.CrossRepo.DotWilkenThirdDiagonalInfinity
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientStep
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
open DotWilkenSuccessorOuterPacket DotWilkenLimitInnerRank
open DotWilkenLimitInnerPacket
open DotWilkenLimitInnerBadge
open DotWilkenLimitInnerFan DotWilkenLimitInnerMark DotWilkenLimitInnerPoint
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenLimitInnerPrefix DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerGrid DotWilkenThirdDiagonalInfinity
open DotWilkenLimitInnerOuter DotWilkenCompositeCoefficientStep
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)





open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy DotWilkenThirdDiagonalClimb DotWilkenThirdDiagonalGrid DotWilkenThirdDiagonalPackets DotWilkenThirdDiagonalClosed
open DotAnswerCoreWall (O A)
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapAll
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeMixedRoomOrder (mixed_host_closed)
open DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder

open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomSuccessor
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open RnCarlsonRecurrence
open RnCarlsonRecurrence RnCanonicalValueLimit RnCarlsonIncompressible Proofs.N61 Proofs.N27

open DotWilkenLimitInnerRank
theorem arbitrary_cycle_room_iff_position_divisibility {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a j δ : O} (OP : 0<outer) (T : ArbMarker outer R δ) (e : ArbCycleUpTo outer R δ a ≃o Set.Iio j) :
    ∀ (η : O) (b : ArbCycleUpTo outer R δ a), η<b.1 →
      (ArbRoom outer R b.1 δ (kappaVal R (arbResid outer δ+η)) ↔
        η=0 ∨ (0<(e b).1 ∧ (ω:O)^η∣(e b).1)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro b lb
    obtain ⟨CP,CA,D,BH,E,M⟩ := b.2.2
    have B := b.2.2
    have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl|⟨γ,rfl⟩|Lim
    · simp only [add_zero,true_or,iff_true]
      exact arb_room_mono (T.baseline B)
        (kappaVal_le_lhVal hR ((arbResid_lt E CA D).trans bA))
    · have X : Order.succ γ=γ+1 := Order.succ_eq_add_one γ
      have L : γ<b.1 := (Order.lt_succ γ).trans lb
      have LA := shift_index_lt_base E CA D L
      let P (c : ArbCycleUpTo outer R δ a) := ArbRoom outer R c.1 δ (kappaVal R (arbResid outer δ+γ))
      have F := arbitrary_wall_index_successor_iff_cofinal hR T B OP LA (le_self_add : arbResid outer δ≤arbResid outer δ+γ)
      have C := cofinal_cycle_order_iff hR e b P
      have V : arbResid outer δ+Order.succ γ=(arbResid outer δ+γ)+1 := by rw [X,add_assoc]
      rw [V]
      constructor
      · intro Input
        obtain ⟨p,Cof⟩ := C.1 (fun z Z=>by
          obtain ⟨c,Q,Lc,Hc,Wc⟩ := F.1 Input z Z
          exact ⟨⟨c,Lc.le.trans b.2.1,Hc⟩,Q,Lc,Wc⟩)
        refine .inr ⟨p,?_⟩
        rw [X]
        apply opow_succ_dvd_of_cofinal
        intro i I
        obtain ⟨k,J,Kb,Q⟩ := Cof i I
        have Xc := (le_add_self : γ≤arbResid outer δ+γ).trans
          (le_kappaVal hR (LA.trans bA)) |>.trans_lt Q.1
        have H := (IH γ (Order.lt_succ γ) (e.symm k) Xc).1 Q
        refine ⟨k.1,J,Kb,?_⟩
        rcases H with H0|⟨_,H'⟩
        · rw [H0,opow_zero]; exact one_dvd _
        · simpa only [e.apply_symm_apply] using H'
      · intro Input
        have H : (0:O)<(e b).1 ∧ (ω:O)^(γ+1)∣(e b).1 := by
          rcases Input with Z|Input
          · exact ((Order.lt_succ γ).trans_eq Z).not_ge zero_le |>.elim
          · simpa only [X] using Input
        have DV : ((ω:O)^γ*ω)∣(e b).1 := (opow_add_one (ω:O) γ) ▸ H.2
        obtain ⟨_,Cof⟩ := multiples_cofinal (opow_pos γ omega0_pos) H.1 DV
        let Q (c : ArbCycleUpTo outer R δ a) := (0:O)<(e c).1 ∧ (ω:O)^γ∣(e c).1
        have C' : ∀ z<b.1,∃ c : ArbCycleUpTo outer R δ a,z<c.1 ∧ c<b ∧ Q c := by
          apply (cofinal_cycle_order_iff hR e b Q).2
          refine ⟨H.1,fun i I=>?_⟩
          obtain ⟨w,iw,wb⟩ := Cof i I
          refine ⟨⟨(ω:O)^γ*w,wb.trans (e b).2⟩,iw,wb,?_⟩
          simpa only [Q,e.apply_symm_apply] using
            (show (0:O)<(ω:O)^γ*w ∧ (ω:O)^γ∣(ω:O)^γ*w from ⟨zero_le.trans_lt iw,dvd_mul_right _ _⟩)
        apply F.2
        intro z Z
        obtain ⟨c,zc,cb,Qc⟩ := C' (max z γ) (max_lt Z L)
        have Hc := (le_max_right z γ).trans_lt zc
        have Tc := (IH γ (Order.lt_succ γ) c Hc).2 (.inr Qc)
        exact ⟨c.1,(le_max_left z γ).trans_lt zc,cb,c.2.2,Tc⟩
    · have X := shift_index_lt_base E CA D lb
      have KL : kappaVal R (arbResid outer δ+η)<b.1 := (kappaVal_strictMono hR X bA).trans_eq K
      constructor
      · intro WR
        have F (γ : O) (L : γ<η) :
            γ=0 ∨ (0<(e b).1 ∧ (ω:O)^γ∣(e b).1) := by
          have V := (kappaVal_strictMono hR ((add_lt_add_iff_left _).2 L) (X.trans bA)).le
          exact (IH γ L b (L.trans lb)).1 (arb_room_mono WR V)
        have P0 : 0<(e b).1 := by
          rcases F 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with N|⟨L,_⟩
          · exact (one_ne_zero N).elim
          · exact L
        refine .inr ⟨P0,opow_dvd_of_forall_lt fun γ L=>?_⟩
        rcases F (γ+1) (Lim.add_one_lt L) with N|⟨_,D'⟩
        · exact ((lt_add_one γ).trans_eq N).not_ge zero_le |>.elim
        · exact D'
      · intro H
        have P0 : 0<(e b).1 ∧ (ω:O)^η∣(e b).1 := by
          rcases H with Z|D
          · exact (Lim.pos.ne' Z).elim
          · exact D
        refine ⟨KL,?_⟩
        have XL := isSuccLimit_add (arbResid outer δ) Lim
        haveI : Nonempty (Set.Iio (arbResid outer δ+η)) := ⟨⟨0,XL.pos⟩⟩
        rw [kappaVal_limit hR XL (X.trans bA),
          (isNormal_add_right (arbCrest outer R b.1 δ)).map_iSup Ordinal.bddAbove_of_small]
        apply Ordinal.iSup_le
        intro v
        have U : v.1 < ⨆ u : Set.Iio η,arbResid outer δ+u.1 :=
          v.2.trans_eq ((isNormal_add_right (arbResid outer δ)).apply_of_isSuccLimit Lim)
        obtain ⟨u,V⟩ := Ordinal.lt_iSup_iff.1 U
        have WR := (IH u.1 u.2 b (u.2.trans lb)).2
          (.inr ⟨P0.1,(opow_dvd_opow ω u.2.le).trans P0.2⟩)
        exact (((add_le_add_iff_left _).2 (kappaVal_strictMono hR V
          (((add_lt_add_iff_left _).2 u.2).trans (X.trans bA))).le)).trans WR.2

theorem arbitrary_cycle_overshoot_iff_position_eq_base {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a j δ : O} (OP : 0<outer) (T : ArbMarker outer R δ) (e : ArbCycleUpTo outer R δ a ≃o Set.Iio j)
    (b : ArbCycleUpTo outer R δ a) :
    arbMode outer b.1 δ<muVal R b.1 ↔ (e b).1=b.1 := by
  obtain ⟨CP,CA,D,BH,E,M⟩ := b.2.2
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  have b1 := one_lt_of_eps E
  have lim := NativeMuFirstLevel.eps_limit E b1.pos
  constructor
  · intro S
    apply (cycle_position_le_base b).antisymm
    by_contra! LT
    let i := (e b).1
    have I : i+1<b.1 := lim.add_one_lt LT
    have XS := shift_index_lt_base E CA D I
    have RS : kappaVal R (arbResid outer δ+(i+1))<b.1 := (kappaVal_strictMono hR XS bA).trans_eq K
    have V := (arbitrary_cycle_room_iff_position_divisibility hR OP T e (i+1) b I).1
      (bandHigher_all_room hR BH E CP CA D S RS)
    have Div := (V.resolve_left (lt_add_one i).bot_lt.ne').2
    have iP := (V.resolve_left (lt_add_one i).bot_lt.ne').1
    exact (lt_add_one i).not_ge
      ((Ordinal.right_le_opow (i+1) one_lt_omega0).trans (Ordinal.le_of_dvd iP.ne' Div))
  · intro EQ
    apply (arb_host_overshoot_iff_all_room hR b.2.2).2
    intro r rb
    have D' : (ω:O)^r∣(e b).1 := by
      rw [EQ,←show (ω:O)^b.1=b.1 from E]
      exact opow_dvd_opow ω rb.le
    have V := (arbitrary_cycle_room_iff_position_divisibility hR OP T e r b rb).2 (.inr ⟨EQ.symm ▸ b1.pos,D'⟩)
    have RR : r≤kappaVal R (arbResid outer δ+r) := (le_add_self : r≤arbResid outer δ+r).trans
      (le_kappaVal hR ((shift_index_lt_base E CA D rb).trans bA))
    exact arb_room_mono V RR


theorem arbitrary_exact_terminal_wall_in_native_host_order {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a j δ : O} (OP : 0<outer) (T : ArbMarker outer R δ) (e : ArbCycleUpTo outer R δ a ≃o Set.Iio j)
    (b : ArbCycleUpTo outer R δ a) (Mu : muVal R b.1=arbMode outer b.1 δ) :
    lhVal b.1=arbCrest outer R b.1 δ+lhVal (arbResid outer δ+logend (e b).1) := by
  have B := b.2.2
  obtain ⟨CP,CA,D,BH,E,Q⟩ := B
  have bA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  let i := (e b).1
  have I : i<b.1 := (cycle_position_le_base b).lt_of_ne
    (fun Eq=>Mu.not_gt ((arbitrary_cycle_overshoot_iff_position_eq_base hR OP T e b).2 Eq))
  have Γ : logend i<b.1 := (Wilken2021.logend_le_self i).trans_lt I
  have G1 := Lim.add_one_lt Γ
  have CG := shift_index_lt_base E CA D Γ
  have CG1 := shift_index_lt_base E CA D G1
  have Low : ArbRoom outer R b.1 δ (kappaVal R (arbResid outer δ+logend i)) := by
    apply (arbitrary_cycle_room_iff_position_divisibility hR OP T e (logend i) b Γ).2
    rcases eq_zero_or_pos i with Z|P
    · exact .inl (by rw [Z,←DotWilkenBridgeTransfiniteStrictWall.two_logend_definitions_agree,RnWilken2006Veblen.logend_zero])
    · exact .inr ⟨P,(positive_last_exponent_divisibility P).2 le_rfl⟩
  have V := (arb_room_at_kappa_iff_wall hR b.2.2 CG).1 Low
  refine (le_of_not_gt ?_).antisymm V.2
  intro Too
  have C : kappaVal R (arbResid outer δ+(logend i+1))=lhVal (arbResid outer δ+logend i)+1 := by
    rw [←add_assoc,kappaVal_succ hR]
    exact (by rw [add_assoc]; exact CG1.trans bA)
  have H : ArbRoom outer R b.1 δ (kappaVal R (arbResid outer δ+(logend i+1))) := by
    refine ⟨(kappaVal_strictMono hR CG1 bA).trans_eq
      (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E),?_⟩
    rw [C,←add_assoc]
    exact add_one_le_of_lt Too
  obtain ⟨P,Div⟩ := ((arbitrary_cycle_room_iff_position_divisibility hR OP T e (logend i+1) b G1).1 H).resolve_left
    (lt_add_one _).bot_lt.ne'
  exact (lt_add_one (logend i)).not_ge ((positive_last_exponent_divisibility P).1 Div)

theorem arbitrary_next_host_iff_fixed_position {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a j δ : O} (OP : 0<outer) (T : ArbMarker outer R δ) (e : ArbCycleUpTo outer R δ a ≃o Set.Iio j)
    (b : ArbCycleUpTo outer R δ a) :
    ArbHost outer R (δ+1) b.1 ↔ (e b).1=b.1 := by
  obtain ⟨CP,CA,D,BH,E,Q⟩ := b.2.2
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have M := arbMode_next hR (c:=outer) (δ:=δ) BH E
  exact ⟨fun J=>(arbitrary_cycle_overshoot_iff_position_eq_base hR OP T e b).1 (M.1 J.2.2.2.2.2),
    fun J=>⟨CP,CA,Lim.add_one_lt D,BH,E,M.2 ((arbitrary_cycle_overshoot_iff_position_eq_base hR OP T e b).2 J)⟩⟩

theorem arbitrary_last_room {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a δ : O} (OP : 0<outer) (T : ArbMarker outer R δ) 
    (H : ArbHost outer R δ a) (E : muVal R a=arbMode outer a δ) :
    ∃ z<a,∃ r<a,r∈canonicalRange 2 ∧ lhVal (arbResid outer δ)≤r ∧ ArbRoom outer R a δ r ∧
      ∀ b,z<b → b<a → ArbHost outer R δ b → ArbRoom outer R b δ r → False := by
  obtain ⟨j,_,⟨e⟩⟩ := exists_cycle_order outer R δ a
  let t : ArbCycleUpTo outer R δ a := ⟨a,le_rfl,H⟩
  let i := (e t).1
  let x := arbResid outer δ+logend i
  have I : i<a := (cycle_position_le_base t).lt_of_ne
    (fun eq=>E.not_gt ((arbitrary_cycle_overshoot_iff_position_eq_base hR OP T e t).2 eq))
  have AA := H.2.2.2.1.trans_lt (nativeChainIndex_lt_A 1)
  have X : x<a := shift_index_lt_base H.2.2.2.2.1 H.2.1 H.2.2.1 ((Wilken2021.logend_le_self i).trans_lt I)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR H.2.2.2.1 H.2.2.2.2.1
  have U := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  have J : lhVal a=arbCrest outer R a δ+lhVal x :=
    arbitrary_exact_terminal_wall_in_native_host_order hR OP T e t E
  have Room0 : ArbRoom outer R a δ (lhVal x) := ⟨U,J.ge⟩
  have B : lhVal (arbResid outer δ)≤lhVal x := (add_le_add_iff_left (arbCrest outer R a δ)).1
    ((T.baseline H).2.trans_eq J)
  have L : ¬∀ z<a,∃ b,z<b ∧ b<a ∧ ArbHost outer R δ b ∧ ArbRoom outer R b δ (lhVal x) := by
    intro C
    have N := (arb_room_successor_of_cofinal hR H Room0 C).2
    rw [J,←add_assoc] at N
    exact (lt_add_one _).not_ge N
  push Not at L
  obtain ⟨z,Z,V⟩ := L
  exact ⟨z,Z,lhVal x,U,lhVal_mem (X.trans AA),B,Room0,V⟩



theorem arbitrary_build_anchor {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a δ : O} (T : ArbMarker outer R δ) (AH : a<nativeChainIndex 1)
    (CP : 0<outer) (CA : outer<a) (E : IsEps a) (D : δ<a) (MU : muVal R a=arbMode outer a δ)
    {ι : Type} {F : ι→O} (FL : ∀ i,F i<a) (Cof : ∀ b<a,∃ i,b<F i)
    (Seeds : ∀ i,WideSeed R (F i)) :
    Nonempty (RestartAnchor R a × WideSeed R a) := by
  let H : ArbHost outer R δ a := ⟨CP,CA,D,AH.le,E,MU.ge⟩
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  obtain ⟨z,ZA,r,RA,RC,RB,W,NoEarly⟩ := arbitrary_last_room hR CP T H MU
  let c := max outer (max δ (max z r))
  have ca : c<a := max_lt CA (max_lt D (max_lt ZA RA))
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have c1A := c1.trans AA
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨Z,ZB,ZR⟩ := canonical_positive_seed_rank hR (lhVal_mem c1A) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  obtain ⟨v,VP,Packet0⟩ := DotWilkenLimitInnerPacket.actual_packet hR T H RB W Y Z
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB
  obtain ⟨P,XP,TP,PV,Exact,Bare⟩ := DotWilkenLimitInnerPacket.sampled_packet hR Packet0
  have CR : r≤c := (le_max_right z r).trans ((le_max_right δ _).trans (le_max_right outer _))
  have Loft (u e : O) (EH : e<nativeChainIndex 1) (X : Head P R u e) :
      ∃ b<e,a≤b ∧ ∃ x y,u<x ∧ y<e ∧ R 2 x y ∧ Cell R x y b := by
    obtain ⟨x,X,PX⟩ := X
    obtain ⟨b,BE,CB,U,Cell⟩ := arbitrary_packet_normalizes hR T
      (le_max_left _ _) ((le_max_left _ _).trans (le_max_right outer _)) CP CR c1A EH X (Exact x e PX) YR ZR
    have Ge : a≤b := le_of_not_gt fun BA=>NoEarly b
      (((le_max_left z r).trans ((le_max_right δ _).trans (le_max_right outer _))).trans_lt CB) BA (U BA).1 (U BA).2
    exact ⟨b,BE,Ge,Cell⟩
  exact anchor_seed_from_layer_loft hR AH E XP TP Bare Loft FL Cof Seeds
    ⟨_,W.2,v,VP,PV⟩



#print axioms arbitrary_cycle_room_iff_position_divisibility
#print axioms arbitrary_exact_terminal_wall_in_native_host_order
#print axioms arbitrary_next_host_iff_fixed_position
#print axioms arbitrary_build_anchor
end
end LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
