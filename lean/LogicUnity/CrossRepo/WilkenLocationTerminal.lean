import LogicUnity.CrossRepo.WilkenLocationWidths

/-!
# Terminal bounds at the start and in the interior of each finite section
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

theorem terminal_edge {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (n : ℕ)
    (Q : muVal R a=(ω:O)^edge a (n+1)) :
    let e := edge a (n+1)
    a*(e+1)≤terminalCap R a e ∧ terminalCap R a e<a*(e+1+1) := by
  obtain ⟨w,W,Lo,Hi⟩ := terminal_limit_root_wall hR AA E (edge_limit E n) Q.symm
  rw [(edge_carry E n).2.1] at W
  rw [W] at Lo Hi
  exact ⟨Lo,Hi.trans_eq (mul_add_one _ _).symm⟩

theorem terminal_interior {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (n : ℕ) (P : 0<δ) (B : δ<a)
    (Q : muVal R a=(ω:O)^(edge a (n+1)+δ)) :
    let u := edge a (n+1)+δ
    a*u≤terminalCap R a u ∧ terminalCap R a u<a*(u+1) := by
  dsimp only
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨s,rfl⟩|L
  · exact (P.ne rfl).elim
  · rw [Order.succ_eq_add_one,←add_assoc] at Q ⊢
    have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_eq Q.symm
    obtain ⟨r,RB,C⟩ := terminal_succ_cap hR AA E Q.symm
    rw [tail_cap hR AA E n s ((Order.lt_succ s).trans B) U] at C
    rw [C,mul_add_one a (edge a (n+1)+s+1)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 RB⟩
  · obtain ⟨β,_,_,BA,_,G,_⟩ := tail_limit_grid E (base_mul_lt E (n+1))
      (edge_bound E (n+1)) B L
    rw [cutGrid,←edge_tail] at G
    obtain ⟨w,W,Lo,Hi⟩ := terminal_limit_root_wall hR AA E (isSuccLimit_add _ L) Q.symm
    rw [W,G] at Lo Hi
    rw [add_assoc,(principal_of_eps E).add_eq_right BA] at Hi
    exact ⟨le_self_add.trans Lo,Hi.trans_eq (mul_add_one _ _).symm⟩

theorem terminal_before {R : Rows} (hR : presents (·≤2) false R)
    {a u : O} (AA : a<A) (E : IsEps a) {n : ℕ} (D : diagonalExp a≤u) (T : u<edge a (n+1))
    (N : muVal R a=(ω:O)^u) : terminalCap R a u<a*(edge a (n+1)) := by
  have L := edge_limit E n
  obtain ⟨k,δ,B,rfl⟩ := after_diagonal D T
  rcases eq_zero_or_pos δ with rfl|P
  · rw [add_zero] at N T ⊢
    exact (terminal_edge hR AA E k N).2.trans_le (mul_le_mul_right
      (L.add_one_lt (L.add_one_lt T)).le _)
  exact (terminal_interior hR AA E k P B N).2.trans_le
    (mul_le_mul_right (add_one_le_of_lt T) _)

#print axioms terminal_edge
#print axioms terminal_interior
#print axioms terminal_before
end
end LogicUnity.CrossRepo.WilkenLocation
