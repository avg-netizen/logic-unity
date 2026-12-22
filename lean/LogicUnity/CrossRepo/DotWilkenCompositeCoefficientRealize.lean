import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCell
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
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
theorem composite_positive_marks {u : Tag} {w : List Tag}
    (D : descendingWord (u::w)) (P : 0<lastRank (u::w)) :
    ∀ t∈u::w,0<t.1 := by
  induction w generalizing u with
  | nil =>
    intro t H
    have J := List.mem_singleton.1 H
    subst t
    exact P.trans_le (lastRank_le_head D)
  | cons v w IH =>
    intro t H
    rcases List.mem_cons.1 H with rfl|H
    · exact P.trans_le (lastRank_le_head D)
    · exact IH (List.pairwise_cons.1 D).2 P t H

theorem composite_logend_pos {u : Tag} {w : List Tag}
    (L : IsSuccLimit (wordValue (u::w))) :
    0<logend (wordValue (u::w)) := by
  obtain ⟨p,P⟩ := word_split_last (u:=u) (w:=w)
  rcases eq_zero_or_pos (lastRank (u::w)) with Z|H
  · rw [Z,opow_zero] at P
    have A := P.trans_lt (L.add_one_lt ((lt_add_one p).trans_eq P.symm))
    exact (lt_irrefl _ A).elim
  · have Eq : logend (wordValue (u::w))=lastRank (u::w) := by
      rw [P,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    exact Eq.symm ▸ H

theorem coeffPoint_before_grid {R : Rows} (hR : presents (·≤2) false R)
    {a c β γ ρ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (RA : ρ<a) (L : β<γ) :
    coeffPoint R a c β ρ<coeffHead R a c γ := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have H : lhVal ρ<a := (lhVal_lt_kappaVal_of_lt hR RA AA).trans_eq K
  unfold coeffPoint coeffHead coeffNext
  exact ((add_lt_add_iff_left _).2 H).trans_le (by
    rw [add_assoc]
    exact (add_le_add_iff_left _).2 (coeff_next_before_later_grid E L))

theorem composite_word_realize {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (CP : 0<c) (CA : c<a) (CL : 0<logend c) (Q : coeffQ a c≤muVal R a)
    {u : Tag} {w : List Tag} {p s : O}
    (T : p+wordValue (u::w)=c) (S : s<coeffHead R a c (p+(ω:O)^u.1))
    (Pos : ∀ t∈u::w,0<t.1) (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    CompositeRead R (nuVal R a (coeffQ a c)) (u::w) s (coeffWall R a c) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a (coeffQ a c)
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  induction w generalizing u p s with
  | nil =>
    have B : p+(ω:O)^u.1=c := by simpa only [wordValue,add_zero] using T
    have L : logend c=u.1 := by rw [←B,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self c).trans_lt CA
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      composite_cell hR AH E CP CA CL CP le_rfl (Pos u List.mem_cons_self) L Q
    let t := coeffNext R a c c
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    rw [B] at S
    have V : coeffPoint R a c c u.1=coeffWall R a c := by rw [coeffWall,L]
    rw [V] at TE RE
    refine ⟨_,t,_,S,PT,TE,le_rfl,RP,RT,RE,⟨(t+·),?_,?_⟩,le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      rw [←V]
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩
  | cons u' w IH =>
    let β := p+(ω:O)^u.1
    have F : β+wordValue (u'::w)=c := by simpa only [β,wordValue,add_assoc] using T
    have BC : β<c := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have BP : 0<β := (opow_pos _ omega0_pos).trans_le le_add_self
    have L : logend β=u.1 := by change logend (p+(ω:O)^u.1)=u.1; rw [logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self β).trans_lt (BC.trans CA)
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      composite_cell hR AH E CP CA CL BP BC.le (Pos u List.mem_cons_self) L Q
    let t := coeffNext R a c β
    let e := coeffPoint R a c β u.1
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    have EQ : e≤coeffWall R a c := (coeffPoint_before_grid hR AH E Ra BC).le.trans
      (show coeffHead R a c c≤coeffWall R a c from
        ((add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _)).trans le_self_add)
    have Up : e<coeffHead R a c (β+(ω:O)^u'.1) :=
      coeffPoint_before_grid hR AH E Ra (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    refine ⟨_,t,e,S,PT,TE,EQ,RP,RT,RE,⟨(t+·),?_,?_⟩,
      IH F Up (fun t J=>Pos t (List.mem_cons_of_mem _ J))
        (fun t J=>Seeds t (List.mem_cons_of_mem _ J))⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩

theorem composite_marked_at_root {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (D : descendingWord (u::w))
    (W0 : ω≤wordValue (u::w)) (CA : wordValue (u::w)<a) (CL : IsSuccLimit (wordValue (u::w)))
    (Q : coeffQ a (wordValue (u::w))≤muVal R a)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    let c := wordValue (u::w)
    let v := nuVal R a (coeffQ a c)
    let q := coeffWall R a c
    0<v ∧ CompositeCarry R (u::w) v q ∧ q≤lhVal a ∧ (coeffQ a c<muVal R a→q<lhVal a) := by
  let c := wordValue (u::w)
  let ξ := coeffQ a c
  let v := nuVal R a ξ
  let q := coeffWall R a c
  let s := v+a*(edge a 1+1)
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have CP := omega0_pos.trans_le W0
  have CL0 := composite_logend_pos CL
  obtain ⟨_,_,_,_,_,QB,Strict⟩ := composite_cell hR AH E CP CA CL0 CP le_rfl CL0 rfl Q
  have Pos := composite_positive_marks D ((logend_wordValue_eq_lastRank D) ▸ CL0)
  have S0 : s<coeffHead R a c ((0:O)+(ω:O)^u.1) := by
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
  have CR := composite_word_realize hR AH E CP CA CL0 Q (zero_add c) S0 Pos Seeds
  have SR := composite_start_le CR
  have Chain : CarryChain R v 0 s := chain_in_bar hR AH E Q 0 (bar_bounds QB le_self_add SR)
  have V0 := (nuVal_mem_nuSet hR a1 AA ai Q).1.1
  exact ⟨a1.pos.trans_le (K.symm.trans_le V0),⟨s,Chain,CR,bar_rowone hR a1 AA ai Q QB⟩,
    ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,QB⟩).2,Strict⟩

#print axioms composite_word_realize
#print axioms composite_marked_at_root
end
end LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
