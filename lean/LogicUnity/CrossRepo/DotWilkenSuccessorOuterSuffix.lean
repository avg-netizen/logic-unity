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

namespace LogicUnity.CrossRepo.DotWilkenSuccessorOuterSuffix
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






theorem arbResid_infinite {c δ : O} (W : ω≤δ) : arbResid c δ=logend δ := by
  have D := (omega0_pos.trans_le W).ne'
  unfold arbResid admOffset
  split
  · rw [modeExp,if_neg W.not_gt,innerResid,if_neg D]
  · rw [innerResid,if_neg D]

theorem arbitrary_marked_grid {R : Rows} (hR : presents (·≤2) false R)
    {b outer Δ ξ e endGrid : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (CP : 0<outer) (CA : outer<b) (W : ω≤Δ) (B : Δ<b) (Low : (ω:O)^movingExp b outer≤muVal R b)
    (Small : muVal R b≤arbMode outer b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(movingExp b outer+c)≤s) (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ+b*(movingExp b outer+(c+wordValue w))≤endGrid := by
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
    have JL := (arbitrary_inner_grid_read hR BH E CP CA B Low Small Q PP.1 J).1
    rw [arbGridExp,modeExp,if_neg W.not_gt] at JL
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : movingExp b outer+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : movingExp b outer≤movingExp b outer+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d≤Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have Ud : u∈u::w := List.mem_cons_self
    have Div := limit_grid_rank_seed_forces_local_divisor hR AA E K Q CA D (zero_le.trans_lt CD)
      (DL.trans_lt B) (Exps u Ud) J RP RT PT (TE.trans EW) G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(movingExp b outer+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(movingExp b outer+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ+b*(movingExp b outer+(c+((ω:O)^u.1+wordValue w)))≤endGrid
    rw [←add_assoc c ((ω:O)^u.1) (wordValue w)]
    by_cases L : w=[]
    · rw [L,wordValue,add_zero,←Last L,Jb,D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))


theorem arbitrary_point_grid {R : Rows} (hR : presents (·≤2) false R)
    {a outer Δ c β r : O} (H : ArbHost outer R Δ a)
    (Base : lhVal (arbResid outer Δ)≤r) (Room : ArbRoom outer R a Δ r)
    (W : ω≤Δ) (C : c + (ω : O) ^ β ≤ Δ) :
    let q := arbMode outer a Δ
    let p := nuVal R a q + a*(movingExp a outer+(c+(ω:O)^β))
    let e := p + lhVal β
    e∈blockJBar R a q ∧ R 1 p e ∧ e≤arbCrest outer R a Δ+r := by
  obtain ⟨CP,CA,B,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let δ := c + (ω : O) ^ β
  let q := arbMode outer a Δ
  let v := nuVal R a q
  let j := movingExp a outer+δ
  let p := v + a*j
  let g := p + kappaVal R β
  let e := p + lhVal β
  change e∈blockJBar R a q ∧ R 1 p e ∧ e≤arbCrest outer R a Δ+r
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
  have Crest : arbCrest outer R a Δ=v+a*(movingExp a outer+Δ) := by
    rw [arbCrest,arbGrid,arbGridExp,modeExp,if_neg W.not_gt]
  have F : e≤arbCrest outer R a Δ+r := by
    rw [Crest]
    rcases C.lt_or_eq with L|L
    · have G : e<v+a*(j+1) := by
        change v+a*j+lhVal β<v+a*(j+1)
        rw [mul_add_one,←add_assoc]
        exact (add_lt_add_iff_left _).2 Rr
      exact G.le.trans (((add_le_add_iff_left _).2 (mul_le_mul_right
        (by rw [show j=movingExp a outer+δ from rfl,add_assoc]; exact (add_le_add_iff_left _).2 (add_one_le_of_lt L)) _)).trans le_self_add)
    · have Res : arbResid outer Δ=β := by rw [arbResid_infinite W,←L,Log]
      exact ((add_le_add_iff_left _).2 (Res ▸ Base)).trans_eq (by simp only [p,j,δ,L])
  have BE : e∈blockJBar R a q := by
    simpa only [e,p,j,v,q,add_assoc] using ArbRoom_in_bar hR AA E K CP CA B Q Room
      ((add_le_add_iff_left v).1 (show v+(a*j+lhVal β)≤v+arbOffset outer a Δ r from by
        simpa only [e,p,arbCrest,arbOffset,←add_assoc] using F))
  refine ⟨BE,?_,F⟩
  rcases eq_zero_or_pos β with Z|P
  · have T : e=p := by change p+lhVal β=p; rw [Z,lhVal_zero,add_zero]
    exact T.symm ▸ (rows_refl hR) (by decide : 0 < (1:ℕ)) (by decide : (1:ℕ)≤2) p
  have BG : g∈blockJBar R a q := bar_bounds BE (le_self_add.trans le_self_add) GE
  have G : R 1 p g := by
    have J0 : 0<j := (mul_pos a1.pos (omega0_pos.trans_le le_self_add)).trans_le le_self_add
    have BG' : v+kappaVal R a*j+kappaVal R β∈blockJBar R a q := by rw [K]; exact BG
    have T := (native_grid_to_residual hR AA E Q (i:=j) (j:=j) J0 RK BG').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    simpa only [p,g,K] using T (Log ▸ (moving_tail_reach E CA DP DA).1)
  have Rg : R 1 g e := by
    obtain ⟨i,I⟩ := pa
    change R 1 (p+kappaVal R β) (p+lhVal β)
    rw [I]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai i _ _
      (P.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 (kappaVal_spec hR (EA.trans AA)).2.1.1
  exact (laws hR).trans G Rg

theorem arbitrary_actual_mark_read {R : Rows}  (hR : presents (· ≤ 2) false R)
    {a outer Δ r : O} (H : ArbHost outer R Δ a)
    (Base : lhVal (arbResid outer Δ)≤r) (Room : ArbRoom outer R a Δ r) (W : ω≤Δ)
    {u : Tag} {w : List Tag} {c s : O} (C : c + wordValue (u :: w) = Δ)
    (S : s < nuVal R a (arbMode outer a Δ) + (a*(movingExp a outer+(c+(ω:O)^u.1))))
    (Seeds : ∀ t ∈ u :: w, ∀ y ∈ t.2, 0 < y ∧ y ≤ lhVal t.1) :
    MarkRead R (nuVal R a (arbMode outer a Δ)) (nuVal R a (arbMode outer a Δ)+(a*(movingExp a outer+Δ))) (u :: w) s
      (innerPoint outer R a (arbMode outer a Δ) Δ (lastRank (u :: w))) := by
  obtain ⟨CP,CA,B,AH,E,Q⟩ := H
  have HH : ArbHost outer R Δ a := ⟨CP,CA,B,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  let q := arbMode outer a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a ∣ v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c + (ω : O) ^ u.1 = Δ := by simpa only [wordValue, add_zero] using C
    have T := arbitrary_point_grid hR HH Base Room W F.le
    let p := v + (a*(movingExp a outer+(c+(ω:O)^u.1)))
    let t := innerPoint outer R a q (c + (ω : O) ^ u.1) u.1
    have Pt : p ≤ t := le_self_add
    have Prev : v ≤ p := le_self_add
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change MarkRead R v (v+(a*(movingExp a outer+Δ))) [u] s (innerPoint outer R a q Δ u.1)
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
    let p := v + (a*(movingExp a outer+c'))
    let e := innerPoint outer R a q c' u.1
    have H : lhVal u.1 < a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p ≤ e := le_self_add
    have Pv : v ≤ p := le_self_add
    have T := arbitrary_point_grid hR HH Base Room W Fp.le
    have d : a ∣ p := dvd_add Vd (dvd_mul_right a _)
    have Gap : e<v+a*(movingExp a outer+(c'+(ω:O)^t.1)) := by
      have J : c'+1≤c'+(ω:O)^t.1 := add_one_le_of_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
      exact ((add_lt_add_iff_left p).2 H).trans_le (by
        change v+a*(movingExp a outer+c')+a≤_
        rw [add_assoc,←mul_add_one,add_assoc]
        exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 J) a))
    have J := IH F Gap (fun z Z => Seeds z (List.mem_cons_of_mem _ Z))
    change MarkRead R v (v+(a*(movingExp a outer+Δ))) (u :: t :: w) s (innerPoint outer R a q Δ (lastRank (t :: w)))
    refine ⟨p, e, S, Pt, Gap.le.trans ?_, (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt, K.symm ▸ d⟩, T.2.1, ⟨(p + ·), ?_, ?_⟩, (fun h=>(List.cons_ne_nil _ _ h).elim), J⟩
    · have QQ : c' + (ω : O) ^ t.1 ≤ Δ := by rw [← F, wordValue, ← add_assoc]; exact le_self_add
      have G' : (a*(movingExp a outer+(c'+(ω:O)^t.1))) ≤ (a*(movingExp a outer+Δ)) :=
        mul_le_mul_right ((add_le_add_iff_left _).2 QQ) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U => ⟨(Seeds u (by simp) y U).1, (Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩



#print axioms arbitrary_marked_grid
#print axioms arbitrary_actual_mark_read
end
end LogicUnity.CrossRepo.DotWilkenSuccessorOuterSuffix
