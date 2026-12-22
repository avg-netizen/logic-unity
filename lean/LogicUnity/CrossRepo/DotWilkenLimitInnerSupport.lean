import LogicUnity.CrossRepo.DotWilkenLimitInnerRead
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientSupport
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

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
open DotWilkenCompositeCoefficientSupport
open DotWilkenThirdDiagonalInfinity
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



theorem outer_read_support {R : Rows} {x s t q : O} {w : List Tag}
    (XS : x≤s) (XT : x≤t) (P : OuterRead R x w s t q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ t∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f→OuterRead R (f x) w (f s) (f t) (f q) := by
  classical
  induction w generalizing s with
  | nil =>
    obtain ⟨L,T⟩ := P
    let D : Finset O := {x,s,t,q}
    have X : x∈D := by simp [D]
    have S : s∈D := by simp [D]
    have M : t∈D := by simp [D]
    have Q : q∈D := by simp [D]
    refine ⟨D,X,S,M,Q,?_,fun f C=>⟨cover_mono_le C S Q L,cover_mono_le C M S T⟩⟩
    intro u U
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at U
    rcases U with rfl|rfl|rfl|rfl
    exacts [⟨le_rfl,XS.trans L⟩,⟨XS,L⟩,⟨XT,T.trans L⟩,⟨XS.trans L,le_rfl⟩]
  | cons u w IH =>
    obtain ⟨p,j,e,SP,PT,TE,EQ,RP,RT,RE,⟨g,G,B⟩,Rest⟩ := P
    have XP := XS.trans SP.le
    have XJ := XP.trans PT.le
    have Tail : OuterRead R x w e t q := by
      rcases Rest with ⟨rfl,rfl⟩ | ⟨_,H⟩
      · exact ⟨EQ,TE.le⟩
      · exact H
    obtain ⟨D,DX,DE,DT,DQ,DB,Map⟩ := IH (XJ.trans TE.le) Tail
    let U := insert s (insert p (insert j D)) ∪ u.2.image g
    have In {v : O} (V : v∈insert s (insert p (insert j D))) : v∈U :=
      Finset.mem_union_left _ V
    have I {v : O} (V : v∈D) : v∈U :=
      In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem V)))
    have SS : s∈U := In (Finset.mem_insert_self _ _)
    have PP : p∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have TT : j∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have GP (v) (J : v∈u.2) : g v∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ J)
    refine ⟨U,I DX,SS,I DT,I DQ,?_,?_⟩
    · intro v J
      rcases Finset.mem_union.1 J with J|J
      · rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XS,(SP.trans (PT.trans TE)).le.trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XP,(PT.trans TE).le.trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XJ,TE.le.trans EQ⟩
        · exact DB v J
      · obtain ⟨j,JJ,Eq⟩ := Finset.mem_image.1 J
        rw [←Eq]
        exact ⟨XJ.trans (B _ JJ).1.le,(B _ JJ).2.trans EQ⟩
    · intro f F
      refine ⟨f p,f j,f e,F.1 _ SS _ PP SP,F.1 _ PP _ TT PT,
        F.1 _ TT _ (I DE) TE,cover_mono_le F (I DE) (I DQ) EQ,
        F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RT,F.2.1 _ PP _ (I DE) RE,
        ⟨f∘g,cover_compose_seed F G GP,
          fun y J=>⟨F.1 _ TT _ (GP _ J) (B _ J).1,cover_mono_le F (GP _ J) (I DE) (B _ J).2⟩⟩,
        ?_⟩
      rcases Rest with ⟨WN,J⟩ | ⟨WN,_⟩
      · exact Or.inl ⟨WN,congrArg f J⟩
      · exact Or.inr ⟨WN,Map f (cover_restrict F (fun _ J=>I J))⟩


#print axioms outer_read_support
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
