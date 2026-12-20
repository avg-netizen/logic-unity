import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite

/-!
# Successive relative grid carries

The adjacent grid proof of `DotWilkenBridgeDiagonalCapRaw` uses the
preceding wall only through its upper bound. This allows the step to repeat.
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open RnCarlson2016Part1Sec2
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePostDiagonalTransfinite DotWilkenBridgeMixedCapGeometry
noncomputable section
set_option maxHeartbeats 5400000

theorem carry_after_grid {a r : O} (E : IsEps a) (R : r<nextEps a)
    (W : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+1) :
    let e := cutExp a (r+a)
    relKappa a (a*e)=a*e ∧ relativeWallIndex a (a*e)=a*(e+1) ∧
      ReachWall (rel1 a) (a*e) (a*(e+1)) := by
  let e := cutExp a (r+a)
  let g := cutGrid a r
  let z := a*a
  let x := a*e
  have ap := (one_lt_of_eps E).pos
  have A := addIndec_of_eps E
  have X : x=g+z := by simp only [x,e,g,z,cutGrid,cutExp,←add_assoc,mul_add]
  have XW : x<nextEps a := wide_cut_grid_lt_next E
    ((principal_of_eps (nextEps_isEps a)) R (lt_nextEps a))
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
  have Abs : relativeWallIndex a g+z=g+z := by
    have U := add_le_add_left W z
    rw [add_assoc (cutGrid a r) a 1,add_assoc (cutGrid a r),ZP.add_eq_right LZ] at U
    exact U.antisymm (add_le_add_left ((le_relKappa Q).trans (relKappa_le_relLh A.pos QB)) z)
  have Rel : relativeWallIndex a x=x+a := by rw [X,relativeWall_add E (X.symm.trans_lt XW),ZL,←add_assoc,Abs]
  have D := (relLh_mul_add_opow_shift (q₀:=cutExp a r) (β:=a) A ap Q QB Z ZB).2
  have U : a*(cutExp a r+(ω:O)^a)=x := by rw [X,mul_add,←ZE]; rfl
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

def edge (a : O) (n : ℕ) : O := cutExp a (a*(n:O))

theorem edge_zero (a : O) : edge a 0=a*ω := by simp [edge,cutExp]

theorem edge_one (a : O) : edge a 1=diagonalExp a := by
  simp [edge,diagonalExp]

theorem edge_succ (a : O) (n : ℕ) : edge a (n+1)=edge a n+a := by
  simp only [edge,cutExp,Nat.cast_succ,mul_add_one,add_assoc]

theorem edge_pow {a : O} (E : IsEps a) (n : ℕ) :
    (ω:O)^edge a n=a^(ω+(n:O)) := by
  rw [edge,cutExp,←mul_add,opow_mul,show (ω:O)^a=a from E]

theorem base_mul_lt {a : O} (E : IsEps a) (n : ℕ) : a*(n:O)<nextEps a :=
  (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
    ((natCast_lt_omega0 n).trans ((omega0_le_of_opow_self E).trans_lt (lt_nextEps a)))

theorem edge_carry {a : O} (E : IsEps a) (n : ℕ) :
    let e := edge a (n+1)
    relKappa a (a*e)=a*e ∧ relativeWallIndex a (a*e)=a*(e+1) ∧
      ReachWall (rel1 a) (a*e) (a*(e+1)) := by
  induction n with
  | zero =>
    rw [edge_one]
    exact raw_diagonal_adjacent_grid E
  | succ n IH =>
    have W : relativeWallIndex a (cutGrid a (a*((n+1:ℕ):O)))≤
        cutGrid a (a*((n+1:ℕ):O))+a+1 := by
      change relativeWallIndex a (a*edge a (n+1))≤a*edge a (n+1)+a+1
      rw [IH.2.1,mul_add_one]
      exact le_self_add
    simp only [edge,Nat.cast_succ,mul_add_one]
    simpa only [Nat.cast_succ,mul_add_one] using carry_after_grid E (base_mul_lt E (n+1)) W

#print axioms carry_after_grid
#print axioms edge_zero
#print axioms edge_one
#print axioms edge_succ
#print axioms edge_pow
#print axioms base_mul_lt
#print axioms edge_carry
end
end LogicUnity.CrossRepo.WilkenLocation
