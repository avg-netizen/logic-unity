import LogicUnity.CrossRepo.DotWilkenCubeOuterGrid
import LogicUnity.CrossRepo.DotWilkenCubeOuterCell
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterPrefix
import LogicUnity.CrossRepo.DotWilkenLimitInnerPoint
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

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
open DotWilkenLimitInnerMark (limit_grid_rank_seed_forces_local_divisor)
open DotWilkenLimitInnerPoint DotWilkenSuccessorOuterGrid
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







open DotWilkenCubeOuterRaw DotWilkenCubeOuterTail DotWilkenCubeOuterCaps DotWilkenCubeOuterRoom
open DotWilkenCubeOuterGrid DotWilkenCubeOuterCell
open DotWilkenAckermannEndpointRaw (ackExp)
theorem q_grid_rank_seed_forces_local_divisor {R : Rows}  (hR : presents (· ≤ 2) false R)
    {b ξ p t j d η c : O} {Y : Finset O}
    (AA : b < A) (E : IsEps b) (K : kappaVal R b = b) (Q : ξ ≤ muVal R b)
    (CP : 0<c) (CA : c<b) (D : j = outerExp b c + d) (DP : 0 < d) (DB : d < b) (HB : η < b)
    (Grid : p = nuVal R b ξ + kappaVal R b * j)
    (Edge : R 2 (nuVal R b ξ) p) (Reach : R 1 p t) (PE : p ≤ t)
    (TE : t ≤ lhVal b)
    {f : O → O} (Seed : SeedMap R Y f) (Bounds : ∀ y ∈ Y, p < f y ∧ f y ≤ t)
    (Rank : SeedRank R Y (lhVal η)) :
    (ω : O) ^ η ∣ d := by
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have J0 : 0 < j := D.symm ▸ (zero_le.trans_lt (lt_add_of_pos_right _ DP))
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge
  let β := logend d
  have βA : β<b := (Wilken2021.logend_le_self d).trans_lt DB
  have Bd : (ω:O)^β∣d := (positive_last_exponent_divisibility DP).2 le_rfl
  have Raw : ReachWall (rel1 b) (b*j) (b*j+β) := D.symm ▸ cube_outer_tail_reach E CP CA DP DB
  apply dvd_trans (opow_dvd_opow ω ?_) Bd
  apply le_of_not_gt
  intro Βη
  have bb : β + 1 < b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt (Βη.trans HB)
  let r := kappaVal R (β + 1)
  have RL : r < kappaVal R b := kappaVal_strictMono hR bb AA
  have rK : kIndex r = β + 1 := kIndex_kappaVal hR (bb.trans AA)
  have Rβ : r = lhVal β + 1 := kappaVal_succ hR (bb.trans AA)
  have tP : t < p + r := lt_of_not_ge fun F => by
    have PBar : p + r ∈ blockJBar R b ξ := by
      rcases Q.lt_or_eq with N | N
      · unfold blockJBar
        rw [if_pos N]
        have P2 := ((rowTwo_nuVal_iff_mem_blockJ_dvd hR b1 AA bi Q).1 Edge).1.2
        have V := nuVal_succ_eq_lh2_add_kappa hR b1 AA bi N
        exact ⟨(in_bar_lower PP.1).trans le_self_add,
          (((add_lt_add_iff_left _).2 RL).trans_le (add_le_add_left P2 _)).trans_eq V.symm⟩
      · unfold blockJBar
        rw [if_neg N.not_lt]
        exact ⟨(in_bar_lower PP.1).trans le_self_add, F.trans TE⟩
    have R' := (laws hR).between Reach le_self_add F
    have PBar' : v + kappaVal R b * j + r ∈ blockJBar R b ξ := by
      rw [show v + kappaVal R b * j = p from Grid.symm]
      exact PBar
    have H := (native_grid_to_residual hR AA E Q J0 RL PBar').1.1
      (by rwa [show v + kappaVal R b * j = p from Grid.symm])
    rw [rK] at H
    exact (lt_add_one (b * j + β)).not_ge (by rw [add_assoc]; exact Raw.2 H)
  rw [Rβ, ← add_assoc] at tP
  have TT : t ≤ p + lhVal β := Order.lt_add_one_iff.1 tP
  have TT' : t - p ≤ lhVal β := (add_le_add_iff_left _).1
    ((Ordinal.add_sub_cancel_of_le PE).trans_le TT)
  have hβ : lhVal β < b := (lhVal_lt_kappaVal_of_lt hR (Βη.trans HB) AA).trans_eq K
  have R0 := seeded_rank_read_inside_any_grid_cell hR AA E K PP.2 PE (TT'.trans_lt hβ) Seed Bounds Rank
  exact (lhVal_strictMono Βη (HB.trans AA)).not_ge (R0.trans TT')
def qInnerPoint (outer : O) (R : Rows) (a ξ δ β : O) : O :=
  nuVal R a ξ+a*(outerExp a outer+δ)+lhVal β
theorem qArbResid_infinite {c δ : O} (W : ω≤δ) : qArbResid c δ=logend δ := by
  have D := (omega0_pos.trans_le W).ne'
  unfold qArbResid qAdmOffset
  split
  · rw [modeExp,if_neg W.not_gt,outerInnerResid,if_neg D]
  · rw [outerInnerResid,if_neg D]

theorem q_arbitrary_marked_grid {R : Rows} (hR : presents (·≤2) false R)
    {b outer Δ ξ e endGrid : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (CP : 0<outer) (CA : outer<b) (W : ω≤Δ) (B : Δ<b) (Low : (ω:O)^outerExp b outer≤muVal R b)
    (Small : muVal R b≤qArbMode outer b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(outerExp b outer+c)≤s) (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ+b*(outerExp b outer+(c+wordValue w))≤endGrid := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,GB⟩,Last,Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have JL := (q_inner_grid_read hR BH E CP CA B Low Small Q PP.1 J).1
    rw [qArbGridExp,modeExp,if_neg W.not_gt] at JL
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : outerExp b outer+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : outerExp b outer≤outerExp b outer+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d≤Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have Ud : u∈u::w := List.mem_cons_self
    have Div := q_grid_rank_seed_forces_local_divisor hR AA E K Q CP CA D (zero_le.trans_lt CD)
      (DL.trans_lt B) (Exps u Ud) J RP RT PT (TE.trans EW) G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(outerExp b outer+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(outerExp b outer+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ+b*(outerExp b outer+(c+((ω:O)^u.1+wordValue w)))≤endGrid
    rw [←add_assoc c ((ω:O)^u.1) (wordValue w)]
    by_cases L : w=[]
    · rw [L,wordValue,add_zero,←Last L,Jb,D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))


theorem q_arbitrary_point_grid {R : Rows} (hR : presents (·≤2) false R)
    {a outer Δ c β r : O} (H : QArbHost outer R Δ a)
    (Base : lhVal (qArbResid outer Δ)≤r) (Room : QArbRoom outer R a Δ r)
    (W : ω≤Δ) (C : c + (ω : O) ^ β ≤ Δ) :
    let q := qArbMode outer a Δ
    let p := nuVal R a q + a*(outerExp a outer+(c+(ω:O)^β))
    let e := p + lhVal β
    e∈blockJBar R a q ∧ R 1 p e ∧ e≤qArbCrest outer R a Δ+r := by
  obtain ⟨CP,CA,B,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := qArbMode outer a Δ
  let v := nuVal R a q
  let j := outerExp a outer+δ
  let p := v + a*j
  let g := p + kappaVal R β
  let e := p + lhVal β
  change e∈blockJBar R a q ∧ R 1 p e ∧ e≤qArbCrest outer R a Δ+r
  have DP : 0<δ := (opow_pos _ omega0_pos).trans_le le_add_self
  have DA : δ<a := C.trans_lt B
  have EA : β<a := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt DA
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have pa : a ∣ p := dvd_add (K ▸ VX.2.1) (dvd_mul_right a j)
  have GE : g≤e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have RK : kappaVal R β<kappaVal R a := kappaVal_strictMono hR EA AA
  have Log : logend δ=β := by
    change logend (c+(ω:O)^β)=β
    rw [logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
  have Crest : qArbCrest outer R a Δ=v+a*(outerExp a outer+Δ) := by
    rw [qArbCrest,qArbGrid,qArbGridExp,modeExp,if_neg W.not_gt]
  have F : e≤qArbCrest outer R a Δ+r := by
    rw [Crest]
    rcases C.lt_or_eq with L|L
    · have G : e<v+a*(j+1) := by
        change v+a*j+lhVal β<v+a*(j+1)
        rw [mul_add_one,←add_assoc]
        exact (add_lt_add_iff_left _).2 Rr
      exact G.le.trans (((add_le_add_iff_left _).2 (mul_le_mul_right
        (by rw [show j=outerExp a outer+δ from rfl,add_assoc]; exact (add_le_add_iff_left _).2 (add_one_le_of_lt L)) _)).trans le_self_add)
    · have Res : qArbResid outer Δ=β := by rw [qArbResid_infinite W,←L,Log]
      exact ((add_le_add_iff_left _).2 (Res ▸ Base)).trans_eq (by simp only [p,j,δ,L])
  have BE : e∈blockJBar R a q := by
    simpa only [e,p,j,v,q,add_assoc] using QArbRoom_in_bar hR AA E K CP CA B Q Room
      ((add_le_add_iff_left v).1 (show v+(a*j+lhVal β)≤v+qArbOffset outer a Δ r from by
        simpa only [e,p,qArbCrest,qArbOffset,←add_assoc] using F))
  refine ⟨BE,?_,F⟩
  rcases eq_zero_or_pos β with Z|P
  · have T : e=p := by change p+lhVal β=p; rw [Z,lhVal_zero,add_zero]
    exact T.symm ▸ (rows_refl hR) (by decide : 0 < (1:ℕ)) (by decide : (1:ℕ)≤2) p
  have BG : g∈blockJBar R a q := bar_bounds BE (le_self_add.trans le_self_add) GE
  have G : R 1 p g := by
    have J0 : 0<j := ((mul_pos a1.pos CP).trans_le le_add_self).trans_le le_self_add
    have BG' : v+kappaVal R a*j+kappaVal R β∈blockJBar R a q := by rw [K]; exact BG
    have T := (native_grid_to_residual hR AA E Q (i:=j) (j:=j) J0 RK BG').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    simpa only [p,g,K] using T (Log ▸ (cube_outer_tail_reach E CP CA DP DA).1)
  have Rg : R 1 g e := by
    obtain ⟨i,I⟩ := pa
    change R 1 (p+kappaVal R β) (p+lhVal β)
    rw [I]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (P.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (EA.trans AA)).2.1.1
  exact (laws hR).trans G Rg

theorem q_arbitrary_actual_mark_read {R : Rows}  (hR : presents (· ≤ 2) false R)
    {a outer Δ r : O} (H : QArbHost outer R Δ a)
    (Base : lhVal (qArbResid outer Δ)≤r) (Room : QArbRoom outer R a Δ r) (W : ω≤Δ)
    {u : Tag} {w : List Tag} {c s : O} (C : c + wordValue (u :: w) = Δ)
    (S : s < nuVal R a (qArbMode outer a Δ) + (a*(outerExp a outer+(c+(ω:O)^u.1))))
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    MarkRead R (nuVal R a (qArbMode outer a Δ)) (nuVal R a (qArbMode outer a Δ)+(a*(outerExp a outer+Δ))) (u :: w) s
      (qInnerPoint outer R a (qArbMode outer a Δ) Δ (lastRank (u :: w))) := by
  obtain ⟨CP,CA,B,AH,E,Q⟩ := H
  have HH : QArbHost outer R Δ a := ⟨CP,CA,B,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := qArbMode outer a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := q_arbitrary_point_grid hR HH Base Room W F.le
    let p := v + (a*(outerExp a outer+(c+(ω:O)^u.1)))
    let t := qInnerPoint outer R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : v ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change MarkRead R v (v+(a*(outerExp a outer+Δ))) [u] s (qInnerPoint outer R a q Δ u.1)
    rw [← F]
    refine ⟨p, t, S, Pt, le_rfl, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun _=>rfl), le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩
  | cons t w IH =>
    let c' := c + (ω : O) ^ u.1
    have F : c' + wordValue (t :: w) = Δ := by simpa only [c', wordValue, add_assoc] using C
    have Fp : c' < Δ := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have Cu : u.1 < a := ((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (Fp.trans B)
    let p := v + (a*(outerExp a outer+c'))
    let e := qInnerPoint outer R a q c' u.1
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : v ≤ p := le_self_add
    have T := q_arbitrary_point_grid hR HH Base Room W Fp.le
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap : e<v+a*(outerExp a outer+(c'+(ω:O)^t.1)) := by
      have J : c'+1≤c'+(ω:O)^t.1 := add_one_le_of_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
      exact ((add_lt_add_iff_left p).2 H).trans_le (by
        change v+a*(outerExp a outer+c')+a≤_
        rw [add_assoc,←mul_add_one,add_assoc]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 J) a))
    have J := IH F Gap (fun z Z => Seeds z (List.mem_cons_of_mem _ Z))
    change MarkRead R v (v+(a*(outerExp a outer+Δ))) (u :: t :: w) s (qInnerPoint outer R a q Δ (lastRank (t :: w)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun h=>(List.cons_ne_nil _ _ h).elim), J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : (a*(outerExp a outer+(c'+(ω:O)^t.1))) ≤ (a*(outerExp a outer+Δ)) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 QQ) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩




#print axioms q_arbitrary_marked_grid
#print axioms q_arbitrary_actual_mark_read
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterSuffix
