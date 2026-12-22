import LogicUnity.CrossRepo.DotWilkenMovingCoefficientRaw
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenMovingCoefficientTail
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
theorem principal_tail_after_double_grid {a q β : O} (E : IsEps a) (P : 0 < β)
    (βA : β<a) (B : q+(ω:O)^β<nextEps a) (W : relativeWallIndex a (cutGrid a q) ≤ cutGrid a q+a+a) :
    let δ := q+(ω:O)^β
    relKappa a (cutGrid a δ)=cutGrid a δ ∧
      relativeWallIndex a (cutGrid a δ)=cutGrid a δ+β ∧
        ReachWall (rel1 a) (cutGrid a δ) (cutGrid a δ+β) := by
  let z := a*(ω:O)^β
  let g := cutGrid a q
  let δ := q+(ω:O)^β
  let x := cutGrid a δ
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have X : x=g+z := by simp only [x,g,z,δ,cutGrid,cutExp,←add_assoc,mul_add]
  have XW : x < nextEps a := wide_cut_grid_lt_next E B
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
    have A0 : (cutGrid a q+a+a)+z=g+z := by
      calc
        _ = g+((a+a)+z) := by simp only [g,add_assoc]
        _ = _ := by rw [ZP.add_eq_right LZ]
    exact (add_le_add_left W z).trans_eq A0
  have Rel : relativeWallIndex a x=x+β := by
    rw [X,relativeWall_add E (X.symm.trans_lt XW),ZL,←add_assoc,Aabs]
  have D := (relLh_mul_add_opow_shift (q₀:=cutExp a q) (β:=β) A P Q QB Z ZB).2
  rw [show a*(cutExp a q+(ω:O)^β)=x by rw [X]; exact mul_add _ _ _] at D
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
  change m=(a*cutExp a δ+β)/a at EQ
  rw [Ordinal.mul_add_div _ ap.ne',Ordinal.div_eq_zero_of_lt βA,add_zero] at EQ
  have K : relKappa a x=x := J.trans (congrArg (a*·) EQ)
  have H := relLh_spec A.pos KB
  change ReachWall (rel1 a) (relKappa a x) (relativeWallIndex a x) at H
  rw [K,Rel] at H
  exact ⟨K,Rel,H⟩

theorem double_tail_wall_le {a r : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+a) :
    ∀ δ<a,relativeWallIndex a (cutGrid a (r+δ))≤cutGrid a (r+δ)+a+a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨q,rfl⟩|L
    · simp only [add_zero]
      exact Start
    · have Q := (Order.lt_succ q).trans B
      have J : cutGrid a (r+Order.succ q)=cutGrid a (r+q)+a := by
        rw [cutGrid,cutGrid,Order.succ_eq_add_one,←add_assoc,cutExp_succ,mul_add_one]
      rw [J,relativeWall_add_base E (wide_cut_grid_lt_next E (offset_lt_next R Q))]
      exact (by
        simpa only [add_assoc] using add_le_add_left (IH q (Order.lt_succ q) Q) a)
    · obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
      have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
      have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
      have B' := Eq.trans_lt (offset_lt_next R B)
      have G := (principal_tail_after_double_grid E P βA B' (IH q Q (Q.trans B))).2.1
      rw [Eq] at G
      rw [G,add_assoc]
      exact (add_le_add_iff_left _).2 (βA.le.trans le_self_add)

theorem double_tail_limit_grid {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+a) (B : δ<a) (L : IsSuccLimit δ) :
    ∃ β,β=logend δ ∧ 0<β ∧ β<a ∧ relKappa a (cutGrid a (r+δ))=cutGrid a (r+δ) ∧
      relativeWallIndex a (cutGrid a (r+δ))=cutGrid a (r+δ)+β ∧
      ReachWall (rel1 a) (cutGrid a (r+δ)) (cutGrid a (r+δ)+β) := by
  obtain ⟨q,Q,β,P,Align,F,_⟩ := limit_index_aligned_last_power L
  have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
  have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
  have G := principal_tail_after_double_grid E P βA (Eq.trans_lt (offset_lt_next R B))
    (double_tail_wall_le E R Start q (Q.trans B))
  rw [Eq] at G
  obtain ⟨k,J⟩ := Align
  have F0 : δ=(ω:O)^β*(k+1) := by rw [F,J,mul_add_one]
  exact ⟨β,(logend_eq_of_last_power F0).symm,P,βA,G⟩

theorem double_tail_reach {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+a)
    (P : 0<δ) (B : δ<a) :
    ReachWall (rel1 a) (cutGrid a (r+δ)) (cutGrid a (r+δ)+logend δ) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨t,rfl⟩|L
  · exact (P.ne' Z).elim
  · rw [Order.succ_eq_add_one,finite_logend_add_one,add_zero,cutGrid,←add_assoc,cutExp_succ]
    exact rel_isLh_succ_mul (one_lt_of_eps E).pos
  · obtain ⟨β,F,_,_,_,_,G⟩ := double_tail_limit_grid E R Start B L
    exact F ▸ G

#print axioms principal_tail_after_double_grid
#print axioms double_tail_reach
end
end LogicUnity.CrossRepo.DotWilkenMovingCoefficientTail
