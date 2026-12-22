import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientSupport
open DotWilkenCompositeCoefficientRealize
open DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapCNF
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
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
open WilkenBridgePostDiagonalTransfiniteHosts (lastRank_le_head logend_wordValue_eq_lastRank)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
theorem cover_mono_le {R : Rows} {D : Finset O} {f : O→O} (C : IsCovering R D f)
    {x y : O} (X : x∈D) (Y : y∈D) (L : x≤y) : f x≤f y := by
  rcases L.lt_or_eq with L|rfl
  · exact (C.1 _ X _ Y L).le
  · exact le_rfl

theorem cover_compose_seed {R : Rows} {D Y : Finset O} {f g : O→O}
    (C : IsCovering R D f) (G : SeedMap R Y g)
    (B : ∀ u∈Y,g u∈D) : SeedMap R Y (f∘g) :=
  ⟨(fun u U v V L=>C.1 _ (B u U) _ (B v V) (G.1 u U v V L)),
   (fun u U v V L H=>C.2.1 _ (B u U) _ (B v V) (G.2.1 u U v V L H)),
   (fun u U v V L H=>C.2.2 _ (B u U) _ (B v V) (G.2.2 u U v V L H))⟩

theorem cover_restrict {R : Rows} {D U : Finset O} {f : O→O}
    (C : IsCovering R D f) (I : ∀ u∈U,u∈D) : IsCovering R U f :=
  ⟨(fun _ U _ V L=>C.1 _ (I _ U) _ (I _ V) L),
   (fun _ U _ V L=>C.2.1 _ (I _ U) _ (I _ V) L),
   (fun _ U _ V L=>C.2.2 _ (I _ U) _ (I _ V) L)⟩

theorem composite_read_support {R : Rows} {x s q : O} {w : List Tag}
    (XS : x≤s) (P : CompositeRead R x w s q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f→CompositeRead R (f x) w (f s) (f q) := by
  classical
  induction w generalizing s with
  | nil =>
    have L : s≤q := P
    let D : Finset O := {x,s,q}
    have X : x∈D := by simp [D]
    have S : s∈D := by simp [D]
    have Q : q∈D := by simp [D]
    refine ⟨D,X,S,Q,?_,fun f C=>cover_mono_le C S Q L⟩
    intro u U
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at U
    rcases U with rfl|rfl|rfl
    exacts [⟨le_rfl,XS.trans L⟩,⟨XS,L⟩,⟨XS.trans L,le_rfl⟩]
  | cons u w IH =>
    obtain ⟨p,t,e,SP,PT,TE,EQ,RP,RT,RE,⟨g,G,B⟩,Rest⟩ := P
    have XP := XS.trans SP.le
    have XT := XP.trans PT.le
    obtain ⟨D,DX,DE,DQ,DB,Map⟩ := IH (XT.trans TE.le) Rest
    let U := insert s (insert p (insert t D)) ∪ u.2.image g
    have In {v : O} (V : v∈insert s (insert p (insert t D))) : v∈U :=
      Finset.mem_union_left _ V
    have I {v : O} (V : v∈D) : v∈U :=
      In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem V)))
    have SS : s∈U := In (Finset.mem_insert_self _ _)
    have PP : p∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have TT : t∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have GP (v) (J : v∈u.2) : g v∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ J)
    refine ⟨U,I DX,SS,I DQ,?_,?_⟩
    · intro v J
      rcases Finset.mem_union.1 J with J|J
      · rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XS,(SP.trans (PT.trans TE)).le.trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XP,(PT.trans TE).le.trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XT,TE.le.trans EQ⟩
        · exact DB v J
      · obtain ⟨j,JJ,Eq⟩ := Finset.mem_image.1 J
        rw [←Eq]
        exact ⟨XT.trans (B _ JJ).1.le,(B _ JJ).2.trans EQ⟩
    · intro f F
      exact ⟨f p,f t,f e,F.1 _ SS _ PP SP,F.1 _ PP _ TT PT,
        F.1 _ TT _ (I DE) TE,cover_mono_le F (I DE) (I DQ) EQ,
        F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RT,F.2.1 _ PP _ (I DE) RE,
        ⟨f∘g,cover_compose_seed F G GP,
          fun y J=>⟨F.1 _ TT _ (GP _ J) (B _ J).1,cover_mono_le F (GP _ J) (I DE) (B _ J).2⟩⟩,
        Map f (cover_restrict F (fun _ J=>I J))⟩

def GuardedComposite (R : Rows) (w : List Tag) (Z : Finset O) (x q : O) : Prop :=
  CompositeCarry R w x q ∧ ∃ g : O→O,SeedMap R Z g ∧ ∀ z∈Z,x<g z ∧ g z≤q

theorem guarded_composite_support {R : Rows} {x q : O} {w : List Tag} {Z : Finset O}
    (P : GuardedComposite R w Z x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f→GuardedComposite R w Z (f x) (f q) := by
  obtain ⟨⟨s,C,M,RQ⟩,g,GS,GB⟩ := P
  obtain ⟨D,DX,DS,DB,DM⟩ := chain_support C
  obtain ⟨U,UX,US,UQ,UB,UM⟩ := composite_read_support (chain_rows C).1.le M
  let S := (D∪U)∪Z.image g
  have I {u : O} (V : u∈D) : u∈S := Finset.mem_union_left _ (Finset.mem_union_left _ V)
  have J {u : O} (V : u∈U) : u∈S := Finset.mem_union_left _ (Finset.mem_union_right _ V)
  have G (u) (V : u∈Z) : g u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ V)
  refine ⟨S,I DX,J UQ,?_,?_⟩
  · intro u V
    rcases Finset.mem_union.1 V with V|V
    · rcases Finset.mem_union.1 V with V|V
      · exact ⟨(DB _ V).1,(DB _ V).2.trans (composite_start_le M)⟩
      · exact UB _ V
    · obtain ⟨z,H,Eq⟩ := Finset.mem_image.1 V
      rw [←Eq]
      exact ⟨(GB _ H).1.le,(GB _ H).2⟩
  · intro f F
    exact ⟨⟨f s,DM f (cover_restrict F (fun _ H=>I H)),UM f (cover_restrict F (fun _ H=>J H)),
      F.2.1 _ (I DX) _ (J UQ) RQ⟩,
      f∘g,cover_compose_seed F GS G,
      fun z H=>⟨F.1 _ (I DX) _ (G _ H) (GB _ H).1,cover_mono_le F (G _ H) (J UQ) (GB _ H).2⟩⟩

#print axioms composite_read_support
#print axioms guarded_composite_support
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientSupport
