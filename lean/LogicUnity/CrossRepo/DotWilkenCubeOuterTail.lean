import LogicUnity.CrossRepo.DotWilkenCubeOuterRaw
import LogicUnity.CrossRepo.DotWilkenMovingCoefficientRaw
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenCubeOuterTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenBridgePostDiagonalTransfinite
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

open DotWilkenCubeOuterRaw
open DotWilkenAckermannEndpointRaw (ackExp)

def tailExp (a r : O) : O := ackExp a+r
def tailGrid (a r : O) : O := a*tailExp a r

theorem tailExp_succ (a r : O) : tailExp a (r+1)=tailExp a r+1 := by
  rw [tailExp,tailExp,add_assoc]

theorem tailGrid_lt_next {a r : O} (E : IsEps a) (B : r<nextEps a) :
    tailGrid a r<nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  exact (epsMult₁₉ N).1 L ((principal_of_eps N) ((epsMult₁₉ N).1 L L) B)

theorem principal_tail_after_cube_outer_grid {a q β : O} (E : IsEps a) (P : 0 < β)
    (βA : β<a) (B : q+(ω:O)^β<nextEps a) (W : relativeWallIndex a (tailGrid a q) ≤ tailGrid a q+a+a) :
    let δ := q+(ω:O)^β
    relKappa a (tailGrid a δ)=tailGrid a δ ∧
      relativeWallIndex a (tailGrid a δ)=tailGrid a δ+β ∧
        ReachWall (rel1 a) (tailGrid a δ) (tailGrid a δ+β) := by
  let z := a*(ω:O)^β
  let g := tailGrid a q
  let δ := q+(ω:O)^β
  let x := tailGrid a δ
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have X : x=g+z := by simp only [x,g,z,δ,tailGrid,tailExp,←add_assoc,mul_add]
  have XW : x < nextEps a := tailGrid_lt_next E B
  have QW : g < nextEps a := le_self_add.trans_lt (X.symm.trans_lt XW)
  obtain ⟨ZW,ZK,ZL⟩ := wall_of_principal_tail E βA
  have ZP : IsPrincipal (·+·) z := by
    change IsPrincipal (·+·) (a*(ω:O)^β)
    rw [←show (ω:O)^a=a from E,←opow_add]
    exact isPrincipal_add_omega0_opow _
  have LZ : a+a < z := by
    have A0 : a+a < a*ω := by
      rw [←Ordinal.mul_two]
      exact (isNormal_mul_right ap).strictMono (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)
    exact A0.trans_le (mul_le_mul_right (by
      conv_lhs => rw [←opow_one (ω:O)]
      exact (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 P)) a)
  obtain ⟨Q,QB⟩ := has_below_nextEps A (nextEps_spec a) QW
  obtain ⟨Z,ZB⟩ := has_below_nextEps A (nextEps_spec a) ZW
  obtain ⟨Ki,KB⟩ := has_below_nextEps A (nextEps_spec a) XW
  have GW : g ≤ relativeWallIndex a g := (le_relKappa Q).trans (relKappa_le_relLh A.pos QB)
  have Aabs : relativeWallIndex a g+z=g+z := by
    apply le_antisymm _ (add_le_add_left GW z)
    have A0 : (tailGrid a q+a+a)+z=g+z := by
      calc
        _ = g+((a+a)+z) := by simp only [g,add_assoc]
        _ = _ := by rw [ZP.add_eq_right LZ]
    exact (add_le_add_left W z).trans_eq A0
  have Rel : relativeWallIndex a x=x+β := by
    rw [X,relativeWall_add E (X.symm.trans_lt XW),ZL,←add_assoc,Aabs]
  have D := (relLh_mul_add_opow_shift (q₀:=tailExp a q) (β:=β) A P Q QB Z ZB).2
  rw [show a*(tailExp a q+(ω:O)^β)=x by rw [X]; exact mul_add _ _ _] at D
  change relativeWallIndex a x-relKappa a x=relativeWallIndex a z-relKappa a z at D
  rw [Rel,ZL,ZK,Ordinal.add_sub_cancel] at D
  have κle := relKappa_le_relLh A.pos KB
  change relKappa a x ≤ relativeWallIndex a x at κle
  rw [Rel] at κle
  have Eq := Ordinal.add_sub_cancel_of_le κle
  rw [D] at Eq
  obtain ⟨m,J⟩ := (relKappa_dvd_iff A x Ki).2 (dvd_mul_right _ _)
  have EQ := congrArg (·/a) Eq
  rw [J,Ordinal.mul_add_div _ ap.ne',Ordinal.div_eq_zero_of_lt βA,add_zero] at EQ
  change m=(a*tailExp a δ+β)/a at EQ
  rw [Ordinal.mul_add_div _ ap.ne',Ordinal.div_eq_zero_of_lt βA,add_zero] at EQ
  have K : relKappa a x=x := J.trans (congrArg (a*·) EQ)
  have H := relLh_spec A.pos KB
  change ReachWall (rel1 a) (relKappa a x) (relativeWallIndex a x) at H
  rw [K,Rel] at H
  exact ⟨K,Rel,H⟩

theorem cube_tail_wall_le {a r : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (tailGrid a r)≤tailGrid a r+a+a) :
    ∀ δ<a,relativeWallIndex a (tailGrid a (r+δ))≤tailGrid a (r+δ)+a+a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨q,rfl⟩|L
    · simp only [add_zero]
      exact Start
    · have Q := (Order.lt_succ q).trans B
      have J : tailGrid a (r+Order.succ q)=tailGrid a (r+q)+a := by
        rw [tailGrid,tailGrid,Order.succ_eq_add_one,←add_assoc,tailExp_succ,mul_add_one]
      rw [J,relativeWall_add_base E (tailGrid_lt_next E (offset_lt_next R Q))]
      exact (by
        simpa only [add_assoc] using add_le_add_left (IH q (Order.lt_succ q) Q) a)
    · obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
      have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
      have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
      have B' := Eq.trans_lt (offset_lt_next R B)
      have G := (principal_tail_after_cube_outer_grid E P βA B' (IH q Q (Q.trans B))).2.1
      rw [Eq] at G
      rw [G,add_assoc]
      exact (add_le_add_iff_left _).2 (βA.le.trans le_self_add)

theorem cube_tail_limit_grid {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (tailGrid a r)≤tailGrid a r+a+a) (B : δ<a) (L : IsSuccLimit δ) :
    ∃ β,β=logend δ ∧ 0<β ∧ β<a ∧ relKappa a (tailGrid a (r+δ))=tailGrid a (r+δ) ∧
      relativeWallIndex a (tailGrid a (r+δ))=tailGrid a (r+δ)+β ∧
      ReachWall (rel1 a) (tailGrid a (r+δ)) (tailGrid a (r+δ)+β) := by
  obtain ⟨q,Q,β,P,Align,F,_⟩ := limit_index_aligned_last_power L
  have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
  have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
  have G := principal_tail_after_cube_outer_grid E P βA (Eq.trans_lt (offset_lt_next R B))
    (cube_tail_wall_le E R Start q (Q.trans B))
  rw [Eq] at G
  obtain ⟨k,J⟩ := Align
  have F0 : δ=(ω:O)^β*(k+1) := by rw [F,J,mul_add_one]
  exact ⟨β,(logend_eq_of_last_power F0).symm,P,βA,G⟩

theorem cube_tail_reach {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (tailGrid a r)≤tailGrid a r+a+a)
    (P : 0<δ) (B : δ<a) :
    ReachWall (rel1 a) (tailGrid a (r+δ)) (tailGrid a (r+δ)+logend δ) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨t,rfl⟩|L
  · exact (P.ne' Z).elim
  · rw [Order.succ_eq_add_one,finite_logend_add_one,add_zero,tailGrid,←add_assoc,tailExp_succ]
    exact rel_isLh_succ_mul (one_lt_of_eps E).pos
  · obtain ⟨β,F,_,_,_,_,G⟩ := cube_tail_limit_grid E R Start B L
    exact F ▸ G


theorem cube_outer_tail_start {a c : O} (E : IsEps a) (P : 0<c) (C : c<a) :
    relativeWallIndex a (tailGrid a (a*c))≤tailGrid a (a*c)+a+a := by
  change relativeWallIndex a (outerGrid a c)≤outerGrid a c+a+a
  rw [(raw_outer_grid E P C).2.1]
  exact (add_le_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt C).le

theorem cube_outer_tail_reach {a c r : O} (E : IsEps a) (P : 0<c) (C : c<a)
    (R : 0<r) (B : r<a) :
    let x := a*(outerExp a c+r)
    ReachWall (rel1 a) x (x+logend r) := by
  have A := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a))
  simpa only [tailGrid,tailExp,outerExp,add_assoc] using
    cube_tail_reach E A (cube_outer_tail_start E P C) R B

theorem cube_outer_tail_wall {a c r : O} (E : IsEps a) (P : 0<c) (C : c<a)
    (B : r<a) (L : IsSuccLimit r) :
    relativeWallIndex a (a*(outerExp a c+r))=a*(outerExp a c+r)+logend r := by
  have A := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a))
  obtain ⟨β,F,_,_,_,W,_⟩ := cube_tail_limit_grid E A (cube_outer_tail_start E P C) B L
  simpa only [tailGrid,tailExp,outerExp,add_assoc,F] using W

#print axioms principal_tail_after_cube_outer_grid
#print axioms cube_tail_reach
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterTail
