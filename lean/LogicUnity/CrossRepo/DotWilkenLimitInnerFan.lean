import LogicUnity.CrossRepo.DotWilkenLimitInnerPrefix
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

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerFan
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




def InnerFan (R : Rows) (x j : O) : ℕ→O→Prop
  | 0,p => p=j ∧ R 2 x p
  | m+1,p => ∃ s<p,InnerFan R x j m s ∧ R 2 x p

theorem inner_fan_rows {R : Rows} {m : ℕ} {x j p : O} (F : InnerFan R x j m p) :
    j≤p ∧ R 2 x p := by
  induction m generalizing p with
  | zero => exact ⟨F.1.symm.le,F.2⟩
  | succ m IH =>
    obtain ⟨s,S,F,P⟩ := F
    exact ⟨(IH F).1.trans S.le,P⟩

theorem inner_fan_support {R : Rows} {m : ℕ} {x j p : O}
    (XJ : x≤j) (P : InnerFan R x j m p) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ p∈U ∧ (∀ y∈U,x≤y ∧ y≤p) ∧
      ∀ f : O→O,IsCovering R U f→InnerFan R (f x) (f j) m (f p) := by
  induction m generalizing p with
  | zero =>
    obtain ⟨rfl,R⟩ := P
    let U : Finset O := {x,p}
    have X : x∈U := by simp [U]
    have J : p∈U := by simp [U]
    refine ⟨U,X,J,J,?_,fun f C=>⟨rfl,C.2.2 _ X _ J R⟩⟩
    intro y Y
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at Y
    rcases Y with rfl|rfl
    · exact ⟨le_rfl,XJ⟩
    · exact ⟨XJ,le_rfl⟩
  | succ m IH =>
    obtain ⟨s,SP,F,R2⟩ := P
    obtain ⟨D,X,J,S,B,Map⟩ := IH F
    have I {y} (Y : y∈D) : y∈insert p D := Finset.mem_insert_of_mem Y
    have PP : p∈insert p D := Finset.mem_insert_self _ _
    refine ⟨insert p D,I X,I J,PP,?_,?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl|Y
      · exact ⟨(XJ.trans (inner_fan_rows F).1).trans SP.le,le_rfl⟩
      · exact ⟨(B _ Y).1,(B _ Y).2.trans SP.le⟩
    · intro f C
      exact ⟨f s,C.1 _ (I S) _ PP SP,Map f (cover_restrict C (fun _ J=>I J)),
        C.2.2 _ (I X) _ PP R2⟩

theorem inner_finite_grid (a c : O) (m : ℕ) :
    arbGridExp c a (m:O)=movingExp a c+1+(m:O) := by
  rw [arbGridExp,modeExp,if_pos (natCast_lt_omega0 m),add_assoc]
  exact congrArg (movingExp a c+·) (by exact_mod_cast (Nat.add_comm m 1))

theorem inner_fan_read {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ j p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (J : limitCellNext R a ξ c≤j) {m : ℕ} (F : InnerFan R (nuVal R a ξ) j m p) :
    ∃ k,p=nuVal R a ξ+kappaVal R a*k ∧ arbGridExp c a (m:O)≤k := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Grid {t} (T : R 2 (nuVal R a ξ) t) :=
    let B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 T
    on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 B.2 (in_bar_lower B.1)
  induction m generalizing p with
  | zero =>
    obtain ⟨rfl,F⟩ := F
    obtain ⟨k,Kp⟩ := Grid F
    refine ⟨k,Kp,?_⟩
    rw [inner_finite_grid,Nat.cast_zero,add_zero]
    exact (mul_le_mul_iff_right₀ a1.pos).1
      ((add_le_add_iff_left _).1 (J.trans_eq (Kp.trans (by rw [K]))))
  | succ m IH =>
    obtain ⟨s,S,F,P⟩ := F
    obtain ⟨k,Ks,Km⟩ := IH F
    obtain ⟨i,Ip⟩ := Grid P
    have KI := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (Ks.symm.trans_lt (S.trans_eq Ip)))
    refine ⟨i,Ip,?_⟩
    rw [inner_finite_grid,Nat.cast_succ,←add_assoc]
    exact add_one_le_of_lt (by rw [inner_finite_grid] at Km; exact Km.trans_lt KI)

theorem inner_fan_realize {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (m : ℕ) (B : nuVal R a ξ+arbGrid c a (m:O)∈blockJBar R a ξ) :
    InnerFan R (nuVal R a ξ) (limitCellNext R a ξ c) m (nuVal R a ξ+arbGrid c a (m:O)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Va : a∣nuVal R a ξ := (congrArg (fun k=>k∣nuVal R a ξ) K).mp
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row (m : ℕ) (B : nuVal R a ξ+arbGrid c a (m:O)∈blockJBar R a ξ) :
      R 2 (nuVal R a ξ) (nuVal R a ξ+arbGrid c a (m:O)) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B,by rw [K]; exact dvd_add Va (dvd_mul_right a _)⟩
  induction m with
  | zero =>
    refine ⟨?_,Row 0 B⟩
    rw [arbGrid,inner_finite_grid,Nat.cast_zero,add_zero,limitCellNext]
  | succ m IH =>
    have SP : nuVal R a ξ+arbGrid c a (m:O)<nuVal R a ξ+arbGrid c a ((m+1:ℕ):O) := by
      rw [arbGrid,arbGrid,inner_finite_grid,inner_finite_grid,Nat.cast_succ,←add_assoc]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one _))
    exact ⟨_,SP,IH (bar_bounds B le_self_add SP.le),Row _ B⟩

#print axioms inner_fan_support
#print axioms inner_fan_read
#print axioms inner_fan_realize
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerFan
