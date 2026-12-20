import LogicUnity.CrossRepo.WilkenLocationAnchor

/-!
# The fan marks every finite mode, including zero
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeGridCoordinates DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open DotWilkenBridgePostDiagonalRealize DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapDivisibility
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open AnswerCoreFirstChainThreshold
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open WilkenBridgePostDiagonalTransfiniteHosts
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open DotWilkenBridgeStackedRoofGeometry (Cell)
open DotWilkenBridgeStackedRoofSyntax (Head RoofPredicate Transports)
open DotWilkenBridgeMixedAnchorTemplate DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeAfterRestartAnchor DotWilkenBridgeWideSeedFamily
open DotWilkenBridgeLimitWeakPhaseAnchor
open RnCanonicalValueLimit
open RnDepthTwo (Ex)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 6000000

theorem finite_logend (n : ℕ) : logend (n:O)=0 := by
  cases n with
  | zero => simp [logend]
  | succ n =>
    rw [Nat.cast_succ,DotWilkenBridgeFiniteBranchWallsArithmetic.finite_logend_add_one]

theorem fan_support_end {R : Rows} {n : ℕ} {x p t : O}
    (H : PostFan R x n p ∧ p≤t) :
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→PostFan R (f x) n (f p) ∧ f p≤f t := by
  obtain ⟨U,X,P,B,F⟩ := post_fan_support H.1
  have i {v} (V : v∈U) : v∈insert t U := Finset.mem_insert_of_mem V
  refine ⟨insert t U,i X,i P,Finset.mem_insert_self _ _,?_,?_⟩
  · intro y Y
    rcases Finset.mem_insert.1 Y with rfl|Y
    · exact ⟨(B p P).1.trans H.2,le_rfl⟩
    · exact ⟨(B y Y).1,(B y Y).2.trans H.2⟩
  · intro f C
    refine ⟨F f ⟨(fun p U q V=>C.1 p (i U) q (i V)),
      (fun p U q V=>C.2.1 p (i U) q (i V)),(fun p U q V=>C.2.2 p (i U) q (i V))⟩,?_⟩
    rcases H.2.lt_or_eq with L|L
    · exact (C.1 _ (i P) _ (Finset.mem_insert_self _ _) L).le
    · exact (congrArg f L).le

theorem fan_diagonal {R : Rows} (hR : presents (·≤2) false R)
    {b ξ p : O} {n : ℕ} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (Cut : phaseIndex b 0≤muVal R b) (Q : ξ≤muVal R b)
    (P : PostFan R (nuVal R b ξ) n p) :
    diagonalPower b≤muVal R b ∧
      ∃ j,p=nuVal R b ξ+kappaVal R b*j ∧ postExp b n≤j := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  obtain ⟨j,J,JP⟩ := post_fan_grid_lower_bound hR AA E Q P
  refine ⟨le_of_not_gt ?_,j,J,JP⟩
  intro Small
  have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 (post_fan_root_and_rows P).2.1).1
  have J0 := grid_coeff_bound_up_to_diagonal hR AA E (omega0_le_of_opow_self E) le_rfl
    Cut Small Q Z J
  exact J0.not_ge (le_self_add.trans (le_self_add.trans JP))

def finiteMarker {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) : Marker R n where
  test x p t := PostFan R x n p ∧ p≤t
  bounds := by
    rintro x p t ⟨F,U⟩
    obtain ⟨d,D,y,z,s,q,_,G,L,P,_⟩ := post_fan_base F
    exact ⟨(post_fan_root_and_rows F).1,U,(post_fan_root_and_rows F).2.1,y,z,s,q,G,
      (L.trans P).le.trans (D.trans U)⟩
  support := fan_support_end
  realize := by
    rintro a r ⟨D,AH,E,Q⟩ _ _
    rw [mode_finite] at Q
    refine ⟨?_,le_self_add⟩
    rw [crest,baseGrid,indexExp_finite,mode_finite]
    exact (actual_post_diagonal_fan_at_root hR AH E Q).1.2
  read := by
    rintro b ξ p t _ BH E Cut U Q _ ⟨P,_⟩
    have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
    obtain ⟨L,j,J,JP⟩ := fan_diagonal hR BH E Cut Q P
    rw [baseGrid,indexExp_finite,mode_finite]
    refine ⟨?_,fun _=>?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl|N
      · have D := U ⟨BH,E,(diagonal_power_eq E).symm.trans_le L⟩
        simpa only [postPower,postExp,Nat.cast_zero,add_zero,diagonalNext] using D
      · by_contra! Small
        obtain ⟨b1,bi⟩ := admissible_epsilon E
        have Z := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 (post_fan_root_and_rows P).2.1).1
        exact (grid_coeff_below_later_finite_diagonal_mode hR AA E N L Small Q Z J).not_ge JP
    · rw [J,K]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right JP _)
  baseline := by
    rintro a ⟨D,AH,E,Q⟩
    rw [finite_logend,lhVal_zero]
    exact room_zero hR AH E D Q

#print axioms finite_logend
#print axioms fan_support_end
#print axioms fan_diagonal
#print axioms finiteMarker
end
end LogicUnity.CrossRepo.WilkenLocation
