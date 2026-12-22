import LogicUnity.CrossRepo.DotWilkenCubeInnerRead
import LogicUnity.CrossRepo.DotWilkenNonweakPhaseBaseline
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterSuffix
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ranked suffixes past the cube restart. -/

namespace LogicUnity.CrossRepo.DotWilkenCubeInnerSuffix
open RnCarlsonRecurrence (smallInterval_recurrence)
open DotWilkenNonweakPhaseGrid DotWilkenNonweakPhasePrefix DotWilkenNonweakPhaseBaseline
open DotWilkenSuccessorOuterSuffix
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open RnSerialCalibration (rows_refl)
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


open DotWilkenCubeInnerGeometry DotWilkenCubeInnerRooms DotWilkenCubeInnerRead DotWilkenCubeInnerRaw
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)

theorem cinner_grid_rank_seed_forces_local_divisor {R : Rows}  (hR : presents (· ≤ 2) false R)
    {b ξ p t j d η : O} {Y : Finset O}
    (AA : b < A) (E : IsEps b) (K : kappaVal R b = b) (Q : ξ ≤ muVal R b)
    (D : j = ackExp b + d) (DP : 2 < d) (DB : d < b) (HB : η < b)
    (Grid : p = nuVal R b ξ + kappaVal R b * j)
    (Edge : R 2 (nuVal R b ξ) p) (Reach : R 1 p t) (PE : p ≤ t)
    (TE : t ≤ lhVal b)
    {f : O → O} (Seed : SeedMap R Y f) (Bounds : ∀ y ∈ Y, p < f y ∧ f y ≤ t)
    (Rank : SeedRank R Y (lhVal η)) :
    (ω : O) ^ η ∣ d := by
  obtain ⟨b1, bi⟩ := admissible_epsilon E
  let v := nuVal R b ξ
  have J0 : 0 < j := D.symm ▸ (zero_le.trans_lt (lt_add_of_pos_right _ DP.bot_lt))
  have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 Edge
  let β := logend d
  have βA : β<b := (Wilken2021.logend_le_self d).trans_lt DB
  have Bd : (ω:O)^β∣d := (positive_last_exponent_divisibility DP.bot_lt).2 le_rfl
  have Raw : RnKappaIndex.IsLh (rel1 b) (b*j) (b*j+β) := D.symm ▸ cube_raw_tail E DP.le DB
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

theorem cinner_marked_grid {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ e endGrid : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (W : ω≤Δ) (B : Δ<b) (Low : ackQ b≤muVal R b)
    (Small : muVal R b≤cubeMode b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(ackExp b+c)≤s)
    (Guard : nuVal R b ξ+b*(ackExp b+2)≤s) (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ+b*(ackExp b+(c+wordValue w))≤endGrid := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,GB⟩,Last,Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j,J⟩ := DotAnswerCoreWall.on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have JL := (cube_inner_grid_read hR BH E B Low Small Q RP J).1
    rw [cubeGridExp,add_assoc,two_add_of_omega_le W] at JL
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : ackExp b+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : ackExp b≤ackExp b+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d≤Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have D2 : 2<d := (add_lt_add_iff_left _).1 ((mul_lt_mul_iff_right₀ b1.pos).1
      ((add_lt_add_iff_left _).1 ((Guard.trans_lt SP).trans_eq (Jb.trans
        (congrArg (fun v : O=>nuVal R b ξ+b*v) D)))))
    have Ud : u∈u::w := List.mem_cons_self
    have Div := cinner_grid_rank_seed_forces_local_divisor hR AA E K Q D D2
      (DL.trans_lt B) (Exps u Ud) J RP RT PT (TE.trans EW) G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(ackExp b+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(ackExp b+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ+b*(ackExp b+(c+((ω:O)^u.1+wordValue w)))≤endGrid
    rw [←add_assoc c ((ω:O)^u.1) (wordValue w)]
    by_cases L : w=[]
    · rw [L,wordValue,add_zero,←Last L,Jb,D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart (Guard.trans (SP.le.trans PT)) Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))



def cubeInnerPoint (R : Rows) (a ξ δ β : O) : O :=
  nuVal R a ξ+a*(ackExp a+δ)+lhVal β

theorem cinner_point_grid {R : Rows} (hR : presents (·≤2) false R)
    {a Δ c β r : O} (H : CInnerHost R Δ a)
    (Base : lhVal (logend Δ)≤r) (Room : CInnerRoom R a Δ r)
    (W : ω≤Δ) (C : c + (ω : O) ^ β ≤ Δ) :
    let q := cubeMode a Δ
    let p := nuVal R a q + a*(ackExp a+(c+(ω:O)^β))
    let e := p + lhVal β
    e∈blockJBar R a q ∧ R 1 p e ∧ e≤cubeCrest R a Δ+r := by
  obtain ⟨B,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := cubeMode a Δ
  let v := nuVal R a q
  let j := ackExp a+δ
  let p := v + a*j
  let g := p + kappaVal R β
  let e := p + lhVal β
  change e∈blockJBar R a q ∧ R 1 p e ∧ e≤cubeCrest R a Δ+r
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
  have Crest : cubeCrest R a Δ=v+a*(ackExp a+Δ) := by
    rw [cubeCrest,cube_grid_def,cubeGridExp,add_assoc (ackExp a),two_add_of_omega_le W]
  have F : e≤cubeCrest R a Δ+r := by
    rw [Crest]
    rcases C.lt_or_eq with L|L
    · have G : e<v+a*(j+1) := by
        change v+a*j+lhVal β<v+a*(j+1)
        rw [mul_add_one,←add_assoc]
        exact (add_lt_add_iff_left _).2 Rr
      exact G.le.trans (((add_le_add_iff_left _).2 (mul_le_mul_right
        (by rw [show j=ackExp a+δ from rfl,add_assoc]; exact (add_le_add_iff_left _).2 (add_one_le_of_lt L)) _)).trans le_self_add)
    · have Res : logend Δ=β := by rw [←L,Log]
      exact ((add_le_add_iff_left _).2 (Res ▸ Base)).trans_eq (by simp only [p,j,δ,L])
  have BE : e∈blockJBar R a q := cube_inner_room_bar hR ⟨B,AH,E,Q⟩ Room
    (le_self_add.trans le_self_add) F
  refine ⟨BE,?_,F⟩
  rcases eq_zero_or_pos β with Z|P
  · have T : e=p := by change p+lhVal β=p; rw [Z,lhVal_zero,add_zero]
    exact T.symm ▸ (rows_refl hR) (by decide : 0 < (1:ℕ)) (by decide : (1:ℕ)≤2) p
  have BG : g∈blockJBar R a q := bar_bounds BE (le_self_add.trans le_self_add) GE
  have G : R 1 p g := by
    have J0 : 0<j := DP.trans_le le_add_self
    have BG' : v+kappaVal R a*j+kappaVal R β∈blockJBar R a q := by rw [K]; exact BG
    have T := (native_grid_to_residual hR AA E Q (i:=j) (j:=j) J0 RK BG').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    have WO : ω≤(ω:O)^β := by
      simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P)
    have D2 : 2≤δ := (natCast_lt_omega0 2).le.trans (WO.trans le_add_self)
    simpa only [p,g,K] using T (Log ▸ (cube_raw_tail E D2 DA).1)
  have Rg : R 1 g e := by
    obtain ⟨i,I⟩ := pa
    change R 1 (p+kappaVal R β) (p+lhVal β)
    rw [I]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (P.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (EA.trans AA)).2.1.1
  exact (laws hR).trans G Rg

theorem cinner_actual_mark_read {R : Rows}  (hR : presents (· ≤ 2) false R)
    {a Δ r : O} (H : CInnerHost R Δ a)
    (Base : lhVal (logend Δ)≤r) (Room : CInnerRoom R a Δ r) (W : ω≤Δ)
    {u : Tag} {w : List Tag} {c s : O} (C : c + wordValue (u :: w) = Δ)
    (S : s < nuVal R a (cubeMode a Δ) + (a*(ackExp a+(c+(ω:O)^u.1))))
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    MarkRead R (nuVal R a (cubeMode a Δ)) (nuVal R a (cubeMode a Δ)+(a*(ackExp a+Δ))) (u :: w) s
      (cubeInnerPoint R a (cubeMode a Δ) Δ (lastRank (u :: w))) := by
  obtain ⟨B,AH,E,Q⟩ := H
  have HH : CInnerHost R Δ a := ⟨B,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := cubeMode a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := cinner_point_grid hR HH Base Room W F.le
    let p := v + (a*(ackExp a+(c+(ω:O)^u.1)))
    let t := cubeInnerPoint R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : v ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change MarkRead R v (v+(a*(ackExp a+Δ))) [u] s (cubeInnerPoint R a q Δ u.1)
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
    let p := v + (a*(ackExp a+c'))
    let e := cubeInnerPoint R a q c' u.1
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : v ≤ p := le_self_add
    have T := cinner_point_grid hR HH Base Room W Fp.le
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap : e<v+a*(ackExp a+(c'+(ω:O)^t.1)) := by
      have J : c'+1≤c'+(ω:O)^t.1 := add_one_le_of_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
      exact ((add_lt_add_iff_left p).2 H).trans_le (by
        change v+a*(ackExp a+c')+a≤_
        rw [add_assoc,←mul_add_one,add_assoc]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 J) a))
    have J := IH F Gap (fun z Z => Seeds z (List.mem_cons_of_mem _ Z))
    change MarkRead R v (v+(a*(ackExp a+Δ))) (u :: t :: w) s (cubeInnerPoint R a q Δ (lastRank (t :: w)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun h=>(List.cons_ne_nil _ _ h).elim), J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : (a*(ackExp a+(c'+(ω:O)^t.1))) ≤ (a*(ackExp a+Δ)) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 QQ) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩




#print axioms cinner_marked_grid
#print axioms cinner_actual_mark_read
end
end LogicUnity.CrossRepo.DotWilkenCubeInnerSuffix
