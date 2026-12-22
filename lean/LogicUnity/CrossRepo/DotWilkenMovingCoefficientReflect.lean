import LogicUnity.CrossRepo.DotWilkenMovingCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientReflect
open DotWilkenMovingCoefficientRealize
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
open DotWilkenBridgeLimitWeakNormalize DotWilkenBridgeUniformRestartFan DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
def GuardedMovingCarry (R : Rows) (Y Z : Finset O) (x q : O) : Prop :=
  MarkedMovingCarry R Y x q ∧ ∃ g : O→O,SeedMap R Z g ∧ ∀ z∈Z,x<g z ∧ g z≤q

theorem guarded_moving_support {R : Rows} {x q : O} {Y Z : Finset O}
    (J : GuardedMovingCarry R Y Z x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f → GuardedMovingCarry R Y Z (f x) (f q) := by
  obtain ⟨⟨s,p,t,C,SP,PT,TQ,RP,RT,RQ,RX,h,HS,HB⟩,g,GS,GB⟩ := J
  obtain ⟨D,DX,DS,B,Map⟩ := chain_support C
  let U := (insert p (insert t (insert q D)) ∪ Y.image h) ∪ Z.image g
  have In {u : O} (D : u∈insert p (insert t (insert q D))) : u∈U :=
    Finset.mem_union_left _ (Finset.mem_union_left _ D)
  have I {u : O} (D : u∈D) : u∈U :=
    In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem D)))
  have PP : p∈U := In (Finset.mem_insert_self _ _)
  have TT : t∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have QQ : q∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have HP (u) (J : u∈Y) : h u∈U :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ J))
  have GP (u) (J : u∈Z) : g u∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ J)
  have XP := (chain_rows C).1.trans SP
  refine ⟨U,I DX,QQ,?_,?_⟩
  · intro y J
    rcases Finset.mem_union.1 J with J|J
    · rcases Finset.mem_union.1 J with J|J
      · rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XP.le,(PT.trans TQ).le⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨(XP.trans PT).le,TQ.le⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨(XP.trans (PT.trans TQ)).le,le_rfl⟩
        · exact ⟨(B _ J).1,(B _ J).2.trans (SP.trans (PT.trans TQ)).le⟩
      · obtain ⟨u,JU,Eq⟩ := Finset.mem_image.1 J
        rw [←Eq]
        exact ⟨(XP.trans PT).le.trans (HB _ JU).1.le,(HB _ JU).2⟩
    · obtain ⟨u,JU,Eq⟩ := Finset.mem_image.1 J
      rw [←Eq]
      exact ⟨(GB _ JU).1.le,(GB _ JU).2⟩
  · intro f F
    have Compose {V : Finset O} {k : O→O} (J : SeedMap R V k) (KV : ∀ u∈V,k u∈U) :
        SeedMap R V (f∘k) := ⟨
      (fun u U v V H=>F.1 _ (KV u U) _ (KV v V) (J.1 u U v V H)),
      (fun u U v V H L=>F.2.1 _ (KV u U) _ (KV v V) (J.2.1 u U v V H L)),
      (fun u U v V H L=>F.2.2 _ (KV u U) _ (KV v V) (J.2.2 u U v V H L))⟩
    have mono {u v : O} (HU : u∈U) (HV : v∈U) (L : u≤v) : f u≤f v := by
      rcases L.lt_or_eq with H|rfl
      · exact (F.1 _ HU _ HV H).le
      · exact le_rfl
    exact ⟨⟨f s,f p,f t,Map f
      ⟨(fun y Y z Z=>F.1 y (I Y) z (I Z)),
        (fun y Y z Z=>F.2.1 y (I Y) z (I Z)),(fun y Y z Z=>F.2.2 y (I Y) z (I Z))⟩,
      F.1 _ (I DS) _ PP SP,F.1 _ PP _ TT PT,F.1 _ TT _ QQ TQ,
      F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RT,F.2.1 _ PP _ QQ RQ,
      F.2.1 _ (I DX) _ QQ RX,f∘h,Compose HS HP,
      fun u J=>⟨F.1 _ TT _ (HP _ J) (HB _ J).1,mono (HP _ J) QQ (HB _ J).2⟩⟩,
      f∘g,Compose GS GP,
      fun u J=>⟨F.1 _ (I DX) _ (GP _ J) (GB _ J).1,mono (GP _ J) QQ (GB _ J).2⟩⟩

theorem reflect_guarded_moving {R : Rows} (hR : presents (·≤2) false R)
    {a q L : O} (H : R 1 a L) (T : q<L) {Y Z : Finset O}
    (P : ∃ x,0<x ∧ GuardedMovingCarry R Y Z x q) :
    ∃ t<a,∃ x,0<x ∧ GuardedMovingCarry R Y Z x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := guarded_moving_support F
  let U := insert (0:O) D
  have I {u : O} (UD : u∈D) : u∈U := Finset.mem_insert_of_mem UD
  have M0 : (0:O)∈U := Finset.mem_insert_self _ _
  have Below (u) (H : u∈U) : u<L := by
    rcases Finset.mem_insert.1 H with rfl|H
    · exact zero_le.trans_lt T
    · exact (B _ H).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f ⟨(fun p P q Q=>C.1 p (I P) q (I Q)),
    (fun p P q Q=>C.2.1 p (I P) q (I Q)),(fun p P q Q=>C.2.2 p (I P) q (I Q))⟩⟩

theorem guarded_moving_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {x q η guard : O} (QH : q<nativeChainIndex 1) (X : 0<x) (G0 : guard+1<A) (G : η≤guard)
    {Y Z : Finset O} (Rank : SeedRank R Y (lhVal η))
    (RankZ : SeedRank R Z (lhVal (guard+1))) (P : GuardedMovingCarry R Y Z x q) :
    ∃ b<q,guard<b ∧ b≤nativeChainIndex 1 ∧ IsEps b ∧ markedQ b η≤muVal R b := by
  have P0 := P
  obtain ⟨⟨s,p,t,C,SP,PT,TQ,_,_,_,RX,_⟩,g,GS,GB⟩ := P
  have XQ : x≤q := (chain_rows C).1.le.trans ((SP.trans (PT.trans TQ)).le)
  obtain ⟨y,z,w,d,e,F,DE,ES,_,_⟩ := C
  obtain ⟨W⟩ := normalized_layer_fan hR QH X (show GridFan R x y z w 0 d from F)
    ((DE.trans ES).le.trans (SP.trans (PT.trans TQ)).le) RX
  let b := W.a
  let k := W.shift
  let ξ := W.ξ
  let v := nuVal R b ξ
  let L := W.local_iso
  obtain ⟨AH,E,Cut⟩ := W.phase
  have G' := seed_map_through_local_chart L GS (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XQ (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-k≤q-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard<b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) G0).not_ge (D0.trans W.endpoint)
  obtain ⟨D,DX,DT,Bounds,Map⟩ := guarded_moving_support P0
  have P' : GuardedMovingCarry R Y Z v (q-k) := by
    rw [show v=x-k from W.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  have H := marked_moving_read_grid hR AH E (G.trans_lt Gbound) Cut W.admitted W.endpoint Rank P'.1
  exact ⟨b,W.base_lt,Gbound,AH,E,(moving_threshold E ((ω:O)^η)).trans_le H⟩

theorem strict_marked_point_reflects_cofinally {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Q : markedQ a η≤muVal R a) (W : markedPoint R a η<lhVal a) :
    ∀ z<a,∃ b,z<b ∧ b<a ∧ η<b ∧ IsEps b ∧ markedQ b η≤muVal R b := by
  intro z Z
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let c := max z η
  have ca := max_lt Z EA
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have G0 := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR (lhVal_mem (EA.trans AA)) (lt_add_one (lhVal η))
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) G0
  have P := (marked_moving_realize hR AH E EP EA Q
    (fun y J=>⟨(YB y J).1,Order.lt_add_one_iff.1 (YB y J).2⟩) VB).1
  have Reach := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  obtain ⟨t,TA,x,X,F⟩ := reflect_guarded_moving hR Reach W P
  obtain ⟨b,BT,U,_,BE,BQ⟩ := guarded_moving_normalizes hR (TA.trans_le AH) X (c1.trans AA)
    (le_max_right _ _) YR VR F
  exact ⟨b,(le_max_left _ _).trans_lt U,BT.trans TA,(le_max_right _ _).trans_lt U,BE,BQ⟩

theorem marked_first_exact {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (EP : 0<η) (EA : η<a)
    (Q : markedQ a η≤muVal R a)
    (Small : ∀ b<a,η<b→IsEps b→muVal R b<markedQ b η) :
    muVal R a=markedQ a η ∧ lhVal a=markedPoint R a η := by
  have P := marked_moving_realize hR AH E EP EA Q (Y:=∅) (Z:=∅) (by simp) (by simp)
  have No : ¬markedPoint R a η<lhVal a := by
    intro W
    obtain ⟨b,_,BA,EB,BE,BQ⟩ := strict_marked_point_reflects_cofinally hR AH E EP EA Q W
      0 (one_lt_of_eps E).pos
    exact (Small b BA EB BE).not_ge BQ
  exact ⟨(le_of_not_gt fun I=>No (P.2.2 I)).antisymm Q,(le_of_not_gt No).antisymm P.2.1⟩

#print axioms guarded_moving_support
#print axioms guarded_moving_normalizes
#print axioms strict_marked_point_reflects_cofinally
#print axioms marked_first_exact
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientReflect
