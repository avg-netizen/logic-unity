import LogicUnity.CrossRepo.DotWilkenBridgeWeakDiagonalSolved
import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomCopy

namespace LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRaw
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open NativeMuFirstLevel RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeGridCoordinates
open DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5500000

def diagonalExp (a : O) : O := cutExp a a
def diagonalPower (a : O) : O := (ω:O)^diagonalExp a
def diagonalNext (a : O) : O := (ω:O)^(diagonalExp a+1)

theorem diagonal_power_eq {a : O} (E : IsEps a) : diagonalPower a=a^(ω+1) := by
  rw [diagonalPower,diagonalExp,cutExp,←mul_add_one,opow_mul,show (ω:O)^a=a from E]

theorem diagonal_next_eq {a : O} (E : IsEps a) : diagonalNext a=a^(ω+1)*ω := by
  rw [diagonalNext,opow_add_one,←diagonalPower,diagonal_power_eq E]

theorem diagonal_exp_lt_next {a : O} (E : IsEps a) : diagonalExp a<nextEps a := by
  have B := nextEps_isEps a
  have J := lt_nextEps a
  exact (principal_of_eps B) ((epsMult₁₉ B).1 J ((omega0_le_of_opow_self E).trans_lt J)) J

theorem raw_diagonal_adjacent_grid {a : O} (E : IsEps a) :
    let e := diagonalExp a
    relKappa a (a*e)=a*e ∧ relativeWallIndex a (a*e)=a*(e+1) ∧
      ReachWall (rel1 a) (a*e) (a*(e+1)) := by
  let e := diagonalExp a
  let g := cutGrid a 0
  let z := a*a
  let x := a*e
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have X : x=g+z := by simp only [x,e,g,z,diagonalExp,cutGrid,cutExp,add_zero,mul_add]
  have XW : x<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (diagonal_exp_lt_next E)
  have ZW : z<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (lt_nextEps a)
  have QW : g<nextEps a := le_self_add.trans_lt (X.symm.trans_lt XW)
  have ZE : z=a*(ω:O)^a := by change a*a=a*(ω:O)^a; rw [show (ω:O)^a=a from E]
  have Za : relativeWallIndex a a=a := by
    have J := relativeWall_add_base (x:=0) E (ap.trans (lt_nextEps a))
    simpa only [relativeWall_lt_base E ap,zero_add] using J
  have ZL : relativeWallIndex a z=z+a := by
    rw [ZE,relativeWall_principal_grid E (ZE.symm.trans_lt ZW),Za]
  have ZK : relKappa a z=z := by
    rw [ZE]
    exact relKappa_mul_opow_eq A a (belowRelEps_of_lt_nextEps A.pos (nextEps_spec a) (ZE.symm.trans_lt ZW))
  have ZP : IsPrincipal (·+·) z := by
    rw [ZE,←show (ω:O)^a=a from E,←opow_add]
    exact isPrincipal_add_omega0_opow _
  have LZ : a+1<z := by
    have U : a+1<a*2 := by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 (one_lt_of_eps E)
    have T : (2:O)<a := (by simpa only [Nat.cast_two] using natCast_lt_omega0 2 : (2:O)<ω).trans_le
      (omega0_le_of_opow_self E)
    exact U.trans ((isNormal_mul_right ap).strictMono T)
  obtain ⟨Q,QB⟩ := has_below_nextEps A (nextEps_spec a) QW
  obtain ⟨Z,ZB⟩ := has_below_nextEps A (nextEps_spec a) (ZE.symm.trans_lt ZW)
  obtain ⟨Ki,KB⟩ := has_below_nextEps A (nextEps_spec a) XW
  have Abs : relativeWallIndex a g+z=g+z := by rw [zero_cut_wall E,add_assoc g a 1,add_assoc g,ZP.add_eq_right LZ]
  have Rel : relativeWallIndex a x=x+a := by rw [X,relativeWall_add E (X.symm.trans_lt XW),ZL,←add_assoc,Abs]
  have D := (relLh_mul_add_opow_shift (q₀:=cutExp a 0) (β:=a) A ap Q QB Z ZB).2
  have U : a*(cutExp a 0+(ω:O)^a)=x := by rw [X,mul_add,←ZE]; rfl
  rw [U,←ZE] at D
  change relativeWallIndex a x-relKappa a x=relativeWallIndex a z-relKappa a z at D
  rw [Rel,ZL,ZK,Ordinal.add_sub_cancel] at D
  have κle := relKappa_le_relLh A.pos KB
  change relKappa a x≤relativeWallIndex a x at κle
  rw [Rel] at κle
  have Eq := Ordinal.add_sub_cancel_of_le κle
  rw [D] at Eq
  obtain ⟨m,J⟩ := (relKappa_dvd_iff A x Ki).2 (dvd_mul_right _ _)
  rw [J,←mul_add_one,show x=a*e from rfl,←mul_add_one] at Eq
  have Eq' : m+1=e+1 := mul_left_cancel₀ ap.ne' Eq
  have Eq'' : m=e := Order.succ_injective (by simpa only [Order.succ_eq_add_one] using Eq')
  have K : relKappa a x=x := J.trans (congrArg (a*·) Eq'')
  have H := relLh_spec A.pos KB
  change ReachWall (rel1 a) (relKappa a x) (relativeWallIndex a x) at H
  rw [K,Rel,show x+a=a*(e+1) from (mul_add_one _ _).symm] at H
  exact ⟨K,Rel.trans (mul_add_one _ _).symm,H⟩

theorem earlier_diagonal_tail_grid_cannot_reach_next {a r z : O} (E : IsEps a)
    (P : 0<r) (B : r<a) (Q : cutGrid a r+a≤z) :
    ¬rel1 a (cutGrid a r) z := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with Z|⟨s,rfl⟩|L
  · exact (P.ne' Z).elim
  · have J : cutGrid a (Order.succ s)=a*(cutExp a s+1) := by rw [Order.succ_eq_add_one,cutGrid,cutExp_succ]
    have H0 := rel_isLh_succ_mul (j:=cutExp a s) (one_lt_of_eps E).pos
    rw [J] at Q ⊢
    exact fun F=>((lt_add_of_pos_right _ (one_lt_of_eps E).pos).trans_le Q).not_ge (H0.2 F)
  · obtain ⟨β,BP,BA,_,_,_,G⟩ := raw_cut_grid_of_limit E B L
    exact fun F=>(((add_lt_add_iff_left _).2 BA).trans_le Q).not_ge (G.2 F)

theorem diagonal_nonterminal_cap_exact {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (M : diagonalPower a<muVal R a) :
    powerCap R a (diagonalExp a)=a*(diagonalExp a+1) := by
  have Rel := (raw_diagonal_adjacent_grid E).2.1
  have L := cutExp_limit a (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)
  exact ((nonterminal_limit_cap_exact hR AA E L M).1 ⟨diagonalExp a,Rel⟩).trans Rel

#print axioms raw_diagonal_adjacent_grid
#print axioms earlier_diagonal_tail_grid_cannot_reach_next
#print axioms diagonal_nonterminal_cap_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapRaw
