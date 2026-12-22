import LogicUnity.CrossRepo.DotWilkenLimitInnerPoint
import LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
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

namespace LogicUnity.CrossRepo.DotWilkenLimitInnerPrefix
open DotWilkenBridgePostDiagonalFan (post_fan_base)
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenLimitInnerSupport DotWilkenCompositeCoefficientSupport DotWilkenLimitInnerRead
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




theorem outer_read_mono {R : Rows} {x s j q t : O} {w : List Tag}
    (P : OuterRead R x w s j q) (H : q≤t) : OuterRead R x w s j t := by
  induction w generalizing s with
  | nil => exact ⟨P.1.trans H,P.2⟩
  | cons u w IH =>
    obtain ⟨p,i,e,S,U,V,B,A,D,C,M,N⟩ := P
    refine ⟨p,i,e,S,U,V,B.trans H,A,D,C,M,?_⟩
    rcases N with L|⟨L,F⟩
    · exact Or.inl L
    · exact Or.inr ⟨L,IH F⟩

theorem outer_read_bounds {R : Rows} {x s j t : O} {w : List Tag}
    (N : w≠[]) (P : OuterRead R x w s j t) :
    s<j ∧ j<t ∧ R 2 x j := by
  induction w generalizing s with
  | nil => exact (N rfl).elim
  | cons u w IH =>
    obtain ⟨p,i,e,S,U,V,B,A,D,C,M,T⟩ := P
    rcases T with ⟨_,rfl⟩|⟨L,P⟩
    · exact ⟨S.trans U,V.trans_le B,D⟩
    · obtain ⟨F,G,H⟩ := IH L P
      exact ⟨(S.trans (U.trans V)).trans F,G,H⟩

def OuterPrefix (R : Rows) (w : List Tag) (x j t : O) : Prop :=
  ∃ s,CarryChain R x 0 s ∧ OuterRead R x w s j t ∧ R 1 x t

theorem outer_prefix_bounds {R : Rows} {x j t : O} {w : List Tag}
    (N : w≠[]) (H : OuterPrefix R w x j t) :
    x<j ∧ j<t ∧ R 2 x j ∧ ∃ y z s d,BeyondCyclePat R x y z s d ∧ d≤j := by
  obtain ⟨s,S,P,_⟩ := H
  obtain ⟨A,B,C⟩ := outer_read_bounds N P
  obtain ⟨d,DS,D⟩ := chain_start S
  obtain ⟨d',D',y,z,w,q,_,G,L,J,_⟩ := post_fan_base (n:=0) D
  exact ⟨(chain_rows S).1.trans A,B,C,y,z,w,q,G,
    (L.trans J).le.trans (D'.trans (DS.trans A.le))⟩

theorem outer_prefix_support {R : Rows} {x j t : O} {w : List Tag}
    (N : w≠[]) (H : OuterPrefix R w x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→OuterPrefix R w (f x) (f j) (f t) := by
  obtain ⟨s,S,P,Rt⟩ := H
  have XS := (chain_rows S).1.le
  obtain ⟨SJ,JT,_⟩ := outer_read_bounds N P
  obtain ⟨U,X,_,J,T,B,F⟩ := outer_read_support XS (XS.trans SJ.le) P
  obtain ⟨V,_,_,D,G⟩ := chain_support S
  have i {v} (h : v∈U) : v∈U∪V := Finset.mem_union_left _ h
  have k {v} (h : v∈V) : v∈U∪V := Finset.mem_union_right _ h
  refine ⟨U∪V,i X,i J,i T,?_,?_⟩
  · intro y A
    rcases Finset.mem_union.1 A with A|A
    · exact B y A
    · exact ⟨(D y A).1,(D y A).2.trans (SJ.trans JT).le⟩
  · intro f C
    exact ⟨f s,G f (cover_restrict C (fun _ H=>k H)),
      F f (cover_restrict C (fun _ H=>i H)),C.2.1 _ (i X) _ (i T) Rt⟩

theorem outer_prefix_actual {R : Rows} (hR : presents (·≤2) false R)
    {a c δ r : O} (CL : IsSuccLimit c) (H : ArbHost c R δ a)
    (Base : lhVal (arbResid c δ)≤r) (Room : ArbRoom c R a δ r)
    {u : Tag} {w : List Tag} (T : wordValue (u::w)=c) (Desc : descendingWord (u::w))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    OuterPrefix R (u::w) (nuVal R a (arbMode c a δ))
      (limitCellNext R a (arbMode c a δ) c) (arbCrest c R a δ+r) := by
  obtain ⟨CP,CA,DA,AH,E,Q⟩ := H
  have HH : ArbHost c R δ a := ⟨CP,CA,DA,AH,E,Q⟩
  let ξ := arbMode c a δ
  let v := nuVal R a ξ
  let s := v+a*(edge a 1+1)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have CL0 := logend_pos_of_limit CL
  have Pos := composite_positive_marks Desc ((logend_wordValue_eq_lastRank Desc) ▸ (T.symm ▸ CL0))
  have S0 : s<limitCellHead R a ξ ((0:O)+(ω:O)^u.1) := by
    have EX : edge a 1+1<movingExp a ((ω:O)^u.1) := by
      have H : edge a 1+1<edge a 2 := by
        rw [edge_succ a 1]; exact (add_lt_add_iff_left _).2 a1
      have U : (2:O)≤(ω:O)^u.1 := by
        have J := (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 (Pos u List.mem_cons_self))
        exact ((show (2:O)≤ω by simpa only [Nat.cast_two] using (natCast_lt_omega0 2).le).trans
          (by simpa only [opow_one] using J))
      exact H.trans_le (by
        rw [edge,cutExp,moving_exp_form,Nat.cast_two]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right U a))
    rw [zero_add]
    exact (add_lt_add_iff_left v).2 ((isNormal_mul_right a1.pos).strictMono EX)
  have P := outerRead_realize hR CL HH Base Room ((zero_add _).trans T) S0 Pos Seeds
  have CB := limit_outer_cell hR CL HH Base Room CP le_rfl CL0 (rfl : logend c=logend c)
  have B : arbCrest c R a δ+r∈blockJBar R a ξ := by
    simpa only [arbCrest,arbOffset,add_assoc] using
      ArbRoom_in_bar hR AA E K CP CA DA Q Room (le_rfl : arbOffset c a δ r≤arbOffset c a δ r)
  have Chain : CarryChain R v 0 s := chain_in_bar hR AH E Q 0
    (bar_bounds CB.2.2.2.2.2.1 le_self_add (composite_start_le (outerRead_composite P)))
  exact ⟨s,Chain,outer_read_mono P CB.2.2.2.2.2.2,bar_rowone hR a1 AA ai Q B⟩

theorem outer_prefix_lower {R : Rows} (hR : presents (·≤2) false R)
    {w : List Tag} (N : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    {a c δ ξ j t : O} (H : OuterPrefix R w (nuVal R a ξ) j t)
    (WC : wordValue w=c) (CL : IsSuccLimit c) (CA : c<a) (DA : δ<a)
    (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (Cut : phaseIndex a 0≤muVal R a) (Q : ξ≤muVal R a) (U : t≤lhVal a) :
    (ω:O)^movingExp a c≤muVal R a ∧
    (muVal R a≤arbMode c a δ→limitCellNext R a ξ c≤j) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨s,S,P,Re⟩ := H
  have Lc : ω≤c := Ordinal.omega0_le_of_isSuccLimit CL
  have W0 : ω≤wordValue w := WC.symm ▸ Lc
  have Wa : wordValue w<a := WC.symm ▸ CA
  have H0 := composite_carry_reads hR AH E N W0 Wa Desc Rank Cut Q U ⟨s,S,outerRead_composite P,Re⟩
  rw [WC] at H0
  refine ⟨H0,fun Small=>?_⟩
  have L := (NativeMuFirstLevel.eps_limit E a1.pos).add_one_lt CA
  have XB : movingExp a c+δ<movingExp a (c+1) := by
    rw [moving_exp_form,moving_exp_form,mul_add_one,add_assoc]
    exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 DA)
  have Small' : muVal R a<(ω:O)^movingExp a (c+1) := Small.trans_lt (by
    rw [arbMode,limit_arb_admission CL]; exact (isNormal_opow one_lt_omega0).strictMono XB)
  obtain ⟨k,KS,KK⟩ := chain_grid hR AA E Q S
  have D0 : nuVal R a ξ+a*diagonalExp a≤s := by
    rw [KS,K,←edge_one]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right KK.le _)
  have M : movingExp a 0≤diagonalExp a := by
    rw [movingExp,add_zero,diagonalExp,cutExp]
    exact le_self_add
  have Start := ((add_le_add_iff_left (nuVal R a ξ)).2 (mul_le_mul_right M a)).trans D0
  exact (outer_read_last_grid hR AH E (one_lt_omega0.le.trans Lc) L Cut Small' Q U
    N Desc Rank (fun u J=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
      (tag_pow_le_word_value J)).trans_lt Wa) ((zero_add _).trans WC) (fun _ _=>dvd_zero _) D0 Start P).1

#print axioms outer_prefix_support
#print axioms outer_prefix_actual
#print axioms outer_prefix_lower
end
end LogicUnity.CrossRepo.DotWilkenLimitInnerPrefix
