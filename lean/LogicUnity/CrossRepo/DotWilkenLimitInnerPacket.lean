import LogicUnity.CrossRepo.DotWilkenLimitInnerBadge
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

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerPacket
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

variable {R : Rows} {outer : O} {δ : O}

/-- The first seed bounds the room, the second forces the base past a
chosen floor. Keeping the two sets separate lets them overlap. -/
def Packet (M : ArbMarker outer R δ) (Y Z : Finset O) (x t : O) : Prop :=
  ∃ p,M.test x p t ∧ R 1 x t ∧
    (∃ f : O→O,SeedMap R Y f ∧ ∀ u∈Y,p<f u ∧ f u≤t) ∧
    (∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤t)

theorem actual_packet (hR : presents (·≤2) false R) (M : ArbMarker outer R δ)
    {a r : O} (H : ArbHost outer R δ a) (L : lhVal (arbResid outer δ)≤r) (W : ArbRoom outer R a δ r)
    (Y Z : Finset O) (YB : ∀ y∈Y,0<y ∧ y≤r) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    ∃ x,0<x ∧ Packet M Y Z x (arbCrest outer R a δ+r) := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (arbMode outer a δ)
  let p := arbCrest outer R a δ
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  have B : p+r∈blockJBar R a (arbMode outer a δ) := by
    simpa only [p,arbCrest,arbOffset,add_assoc] using
      ArbRoom_in_bar hR AA E K CP CA D Q W (le_rfl : arbOffset outer a δ r≤arbOffset outer a δ r)
  have RT := bar_rowone hR a1 AA ai Q B
  have DV : a∣v := K ▸ V.2.1
  have DP : a∣p := dvd_add DV (dvd_mul_right a (arbGridExp outer a δ))
  refine ⟨v,vp,p,M.realize ⟨CP,CA,D,AH,E,Q⟩ L W,RT,
    ⟨(p+·),shift_positive_seed_at_grid hR AA E K DP
      (fun y U=>⟨(YB y U).1,(YB y U).2.trans_lt W.1⟩),?_⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K DV ZB,?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1,(add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z U
    have e0 : 0 < arbGridExp outer a δ := (modeExp_pos δ).trans_le le_add_self
    have V0 : a≤arbGrid outer a δ := by
      simpa only [arbGrid,mul_one] using mul_le_mul_right (one_le_iff_pos.2 e0) a
    exact ⟨lt_add_of_pos_right _ (ZB z U).1,
      ((add_le_add_iff_left _).2 ((ZB z U).2.le.trans V0)).trans le_self_add⟩


theorem packet_support {R : Rows} {outer : O}
    {t x : O} {δ : O} {P : ArbMarker outer R δ} {Y Z : Finset O}
    (J : Packet P Y Z x t) :
    ∃ D : Finset O,x∈D ∧ t∈D ∧ (∀ p∈D,x≤p ∧ p≤t) ∧
      (∀ f : O→O,IsCovering R D f→Packet P Y Z (f x) (f t)) ∧
      (∀ R' f,CrossCover R R' D f→WeakBare R' (f x) (f t)) := by
  obtain ⟨p,W,RT,⟨f,FY,BY⟩,g,G,Q⟩ := J
  obtain ⟨xp,_,_,y,z,s,d,F,DT⟩ := P.bounds W
  obtain ⟨U,UX,UP,UT,UB,M⟩ := P.support W
  let D : Finset O := {y,z,s}
  let S := ((D ∪ U) ∪ Z.image g) ∪ Y.image f
  have incl {p : O} (P : p∈U) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ P))
  have inclD {p : O} (P : p∈D) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ P))
  have memx := incl UX
  have memy : y∈S := inclD (by simp [D])
  have memz : z∈S := inclD (by simp [D])
  have mems : s∈S := inclD (by simp [D])
  have memp := incl UP
  have memt := incl UT
  have gS (u) (U : u∈Z) : g u∈S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have fS (u) (U : u∈Y) : f u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  refine ⟨S,memx,memt,?_,?_,?_⟩
  · intro u U0
    simp only [S,Finset.mem_union,Finset.mem_image] at U0
    rcases U0 with (((U0|U0)|⟨u,U0,rfl⟩)|⟨u,U0,rfl⟩)
    · simp only [D,Finset.mem_insert,Finset.mem_singleton] at U0
      have D0 := DT
      have S1 := F.2.2.2.1.le.trans D0
      have Z1 := F.2.2.1.le.trans S1
      have Y1 := F.2.1.le.trans Z1
      rcases U0 with rfl|rfl|rfl
      · exact ⟨F.1.le,Y1⟩
      · exact ⟨(F.1.trans F.2.1).le,Z1⟩
      · exact ⟨(F.1.trans (F.2.1.trans F.2.2.1)).le,S1⟩
    · exact UB _ U0
    · exact ⟨(Q _ U0).1.le,(Q _ U0).2⟩
    · exact ⟨xp.le.trans (BY _ U0).1.le,(BY _ U0).2⟩
  · intro h C
    have N {u v : O} (U : u∈S) (V : v∈S) (L : u≤v) : h u≤h v := by
      rcases L.lt_or_eq with J|rfl
      · exact (C.1 _ U _ V J).le
      · exact le_rfl
    have Compose {V : Finset O} {k : O→O} (F : SeedMap R V k) (KV : ∀ u∈V,k u∈S) :
        SeedMap R V (h∘k) := ⟨
      (fun u U v V J=>C.1 _ (KV u U) _ (KV v V) (F.1 u U v V J)),
      (fun u U v V J L=>C.2.1 _ (KV u U) _ (KV v V) (F.2.1 u U v V J L)),
      (fun u U v V J L=>C.2.2 _ (KV u U) _ (KV v V) (F.2.2 u U v V J L))⟩
    refine ⟨h p,
      M h ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
        (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
        (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩,
      C.2.1 _ memx _ memt RT,⟨h∘f,Compose FY fS,
        (fun u U=>⟨C.1 _ memp _ (fS u U) (BY u U).1,N (fS u U) memt (BY u U).2⟩)⟩,
      h∘g,Compose G gS,fun u U=>⟨C.1 _ memx _ (gS u U) (Q u U).1,N (gS u U) memt (Q u U).2⟩⟩
  · intro R' h C
    have ST : s≤t := F.2.2.2.1.le.trans DT
    have Smap : h s≤h t := by
      rcases ST.lt_or_eq with L|rfl
      · exact (C.1 _ mems _ memt L).le
      · exact le_rfl
    exact ⟨h y,h z,h s,
      ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
        C.2.2 _ memx _ memy F.2.2.2.2.1,C.2.2 _ memx _ memz F.2.2.2.2.2.1,
        C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩,Smap,C.2.1 _ memx _ memt RT⟩

theorem sampled_packet {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {δ : O} {M : ArbMarker outer R δ} {Y Z : Finset O} {x e : O} (H : Packet M Y Z x e) :
    ∃ P : RoofPredicate,(∀ R,Ex R (P R)) ∧ Transports P ∧ P R x e ∧
      (∀ l t,P R l t→Packet M Y Z l t) ∧
      ∀ R' l t,P R' l t→WeakBare R' l t := by
  obtain ⟨D,X,E,B,M,Bare⟩ := packet_support H
  obtain ⟨P,XP,TP,PV,Map⟩ := sampled_roof_has_cross_cover hR X E B
  refine ⟨P,XP,TP,PV,?_,?_⟩
  · intro l t U
    obtain ⟨f,FX,FE,C⟩ := Map R l t U
    simpa only [FX,FE] using M f (show IsCovering R D f from C)
  · intro R' l t U
    obtain ⟨f,FX,FE,C⟩ := Map R' l t U
    simpa only [FX,FE] using Bare R' f C


theorem packet_normalizes {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a δ : O} (M : ArbMarker outer R δ)
    {guard u x t r : O} {Y Z : Finset O} (CO : outer≤guard) (Guard : δ≤guard) (CL : IsSuccLimit outer) (Gr : r≤guard) (GA : guard+1<A)
    (TH : t<nativeChainIndex 1) (X : u<x) (H : Packet M Y Z x t)
    (RankY : SeedRank R Y r) (RankZ : SeedRank R Z (lhVal (guard+1))) :
    ∃ b<t,guard<b ∧ (b<a → ArbHost outer R δ b ∧ ArbRoom outer R b δ r) ∧
      (∃ p q,u<p ∧ q<t ∧ R 2 p q ∧ Cell R p q b) := by
  obtain ⟨p,Read,RT,⟨f,FY,BY⟩,g,G,GB⟩ := H
  obtain ⟨XP',PT,_,y,z,s,d,F,DT⟩ := M.bounds Read
  obtain ⟨N⟩ := normalized_layer_fan hR TH X (show GridFan R x y z s 0 d from F) DT RT
  let b := N.a
  let k := N.shift
  let ξ := N.ξ
  let v := nuVal R b ξ
  let L := N.local_iso
  obtain ⟨BH,E,Cut⟩ := N.phase
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have XP := XP'.le
  have XT := XP.trans PT
  have G' := seed_map_through_local_chart L G (fun u U=>⟨(GB u U).1.le,(GB u U).2⟩)
  have Pos (u) (U : u∈Z) : 0<g u-k := zero_le.trans_lt
    ((L x (g u) le_rfl XT (GB u U).1.le (GB u U).2).1.2 (GB u U).1)
  have Up (u) (U : u∈Z) : g u-k≤t-k := L.le (GB u U).1.le (GB u U).2 le_rfl
  have D0 := RankZ _ G' Pos _ Up
  have Gbound : guard<b := by
    by_contra! Neg
    exact (lhVal_strictMono (Neg.trans_lt (lt_add_one guard)) GA).not_ge (D0.trans N.endpoint)
  have DA := Guard.trans_lt Gbound
  have CA := CO.trans_lt Gbound
  refine ⟨b,N.base_lt,Gbound,?_,N.cell⟩
  intro _
  obtain ⟨U,_,_,_,Bounds,Map⟩ := M.support Read
  have Read' : M.test v (p-k) (t-k) := by
    rw [show v=x-k from N.start]
    exact Map (·-k) ⟨
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.1.2 J),
      (fun p P q Q J=>(L p q (Bounds p P).1 (Bounds p P).2 (Bounds q Q).1 (Bounds q Q).2).2.2.2 J)⟩
  obtain ⟨Q,Low⟩ := M.read CA DA BH E Cut N.admitted N.endpoint Read'
  refine ⟨⟨CL.pos,CA,DA,BH,E,Q⟩,?_⟩
  rcases Q.lt_or_eq with High|Exact
  · exact bandHigher_all_room hR BH E CL.pos CA DA High (Gr.trans_lt Gbound)
  · have P0 := M.bounds Read'
    have Low0 : (ω:O)^movingExp b outer≤muVal R b := by
      rw [Exact.symm,arbMode,limit_arb_admission CL]
      exact (isNormal_opow one_lt_omega0).monotone le_self_add
    obtain ⟨_,_,G0⟩ := inner_terminal_at_grid hR BH E CL CA DA Low0 Exact.symm.le N.admitted (Low Exact.symm) P0.2.2.1
    have DD := ((rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi N.admitted).1 P0.2.2.1).2
    have FX := seed_map_through_local_chart L FY (fun u U=>⟨XP.trans (BY u U).1.le,(BY u U).2⟩)
    have FB (u) (U : u∈Y) : p-k<f u-k ∧ f u-k≤t-k := by
      exact ⟨(L p (f u) XP PT (XP.trans (BY u U).1.le) (BY u U).2).1.2 (BY u U).1,
        L.le (XP.trans (BY u U).1.le) (BY u U).2 le_rfl⟩
    have Cap : (t-k)-(p-k)<b := (add_lt_add_iff_left (p-k)).1
      ((Ordinal.add_sub_cancel_of_le P0.2.1).trans_lt
        (N.endpoint.trans_lt ((bandWall_before_next_cell hR BH E CL.pos CA DA Exact.symm).trans_eq
          (congrArg (·+b) G0.symm))))
    have R := seeded_rank_read_inside_any_grid_cell hR AA E K DD P0.2.1 Cap FX FB RankY
    refine ⟨R.trans_lt Cap,?_⟩
    rw [←G0]
    exact (((add_le_add_iff_left _).2 R).trans_eq (Ordinal.add_sub_cancel_of_le P0.2.1)).trans N.endpoint


theorem reflect_packet {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a t L δ : O} {M : ArbMarker outer R δ} {Y Z : Finset O}
    (H : R 1 a L) (T : t<L) (J : ∃ x,0<x ∧ Packet M Y Z x t) :
    ∃ e<a,∃ x,0<x ∧ Packet M Y Z x e := by
  obtain ⟨x,X,P⟩ := J
  obtain ⟨D,DX,DT,B,F,_⟩ := packet_support P
  let D' := insert (0:O) D
  have I {p : O} (h : p∈D) : p∈D' := Finset.mem_insert_of_mem h
  have V (p : O) (U : p∈D') : p<L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B p U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H V
  have Z0 : (0:O)∈D' := Finset.mem_insert_self _ _
  have f0 := (FL _ Z0).antisymm zero_le
  have fx : 0<f x := by simpa only [f0] using C.1 _ Z0 _ (I DX) X
  exact ⟨f t,FA _ (I DT),f x,fx,F f ⟨(fun p U q V=>C.1 p (I U) q (I V)),
    (fun p U q V=>C.2.1 p (I U) q (I V)),(fun p U q V=>C.2.2 p (I U) q (I V))⟩⟩

theorem room_successor_reflects {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a δ r : O} (M : ArbMarker outer R δ) (H : ArbHost outer R δ a)
    (CL : IsSuccLimit outer) (RC : r∈canonicalRange 2) (Floor : lhVal (arbResid outer δ)≤r) (W : ArbRoom outer R a δ (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ ArbHost outer R δ b ∧ ArbRoom outer R b δ r := by
  intro z ZA
  have ⟨CP,CA,D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  let c := max outer (max δ (max z r))
  have ca : c<a := max_lt CA (max_lt D (max_lt ZA ((lt_add_one r).trans W.1)))
  have c1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt ca
  have L := (lhVal_lt_kappaVal_of_lt hR c1 AA).trans_eq K
  obtain ⟨V,VB,VR⟩ := canonical_positive_seed_rank hR (lhVal_mem (c1.trans AA)) L
  obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR RC (lt_add_one r)
  have J := actual_packet hR M H Floor (arb_room_mono W (lt_add_one r).le) Y V
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) VB
  have Reach : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR AA).2.1.1
  rw [K] at Reach
  have TL : arbCrest outer R a δ + r < lhVal a :=
    ((add_lt_add_iff_left _).2 (lt_add_one r)).trans_le W.2
  obtain ⟨t,TA,x,X,P⟩ := reflect_packet hR Reach TL J
  obtain ⟨b,BT,CB,V,_⟩ := packet_normalizes hR M (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right outer _)) CL
    ((le_max_right z r).trans ((le_max_right δ _).trans (le_max_right outer _))) (c1.trans AA) (TA.trans_le AH) X P YR VR
  exact ⟨b,((le_max_left z r).trans ((le_max_right δ _).trans (le_max_right outer _))).trans_lt CB,BT.trans TA,V (BT.trans TA)⟩


theorem wall_index_successor_iff_cofinal {R : Rows} {outer : O} (hR : presents (·≤2) false R)
    {a δ x : O} (T : ArbMarker outer R δ) (M : ArbHost outer R δ a) (CL : IsSuccLimit outer) (X : x<a) (Base : arbResid outer δ≤x) :
    ArbRoom outer R a δ (kappaVal R (x+1)) ↔
      ∀ z<a,∃ b,z<b ∧ b<a ∧ ArbHost outer R δ b ∧ ArbRoom outer R b δ (kappaVal R x) := by
  obtain ⟨CP,CA,D,AH,E,Q⟩ := M
  have M : ArbHost outer R δ a := ⟨CP,CA,D,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have XX := X.trans AA
  have LX := (lhVal_lt_kappaVal_of_lt hR X AA).trans_eq K
  rw [kappaVal_succ hR ((Lim.add_one_lt X).trans AA)]
  have FL : lhVal (arbResid outer δ)≤lhVal x := by
    rcases Base.lt_or_eq with F|F
    · exact (lhVal_strictMono F XX).le
    · rw [F]
  constructor
  · intro R z Z
    obtain ⟨b,Bz,Ba,B,WR⟩ := room_successor_reflects hR T M CL (lhVal_mem XX) FL R z Z
    exact ⟨b,Bz,Ba,B,arb_room_mono WR (kappaVal_le_lhVal hR XX)⟩
  · intro C
    have donors (z s : O) (za : z<a) (sr : s≤lhVal x) :
        ∃ b,z<b ∧ b<a ∧ ArbHost outer R δ b ∧ ArbRoom outer R b δ s := by
      obtain ⟨b,Z,B,H,T⟩ := C z za
      have XB := (le_kappaVal hR XX).trans_lt T.1
      exact ⟨b,Z,B,H,arb_room_mono ((arb_room_at_kappa_iff_wall hR H XB).1 T) sr⟩
    have Lower (s : O) : s≤lhVal x → ArbRoom outer R a δ s := by
      induction s using Ordinal.lt_wf.induction with
      | h s IH =>
        intro sr
        rcases Ordinal.zero_or_succ_or_isSuccLimit s with rfl|⟨c,rfl⟩|Lim
        · exact ArbRoom_zero hR AH E CP CA D Q
        · have U : c≤lhVal x := (Order.lt_succ c).le.trans sr
          simpa only [Order.succ_eq_add_one] using arb_room_successor_of_cofinal hR M
            (IH c (Order.lt_succ c) U) (fun z Z=>donors z c Z U)
        · refine ⟨sr.trans_lt LX,?_⟩
          rw [(isNormal_add_right (arbCrest outer R a δ)).apply_of_isSuccLimit Lim]
          exact Ordinal.iSup_le fun q=>(IH q.1 q.2 (q.2.le.trans sr)).2
    exact arb_room_successor_of_cofinal hR M (Lower _ le_rfl) (fun z Z=>donors z _ Z le_rfl)



#print axioms room_successor_reflects
#print axioms wall_index_successor_iff_cofinal
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerPacket
