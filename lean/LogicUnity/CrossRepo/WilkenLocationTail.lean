import LogicUnity.CrossRepo.WilkenLocationCarry

/-!
# Relative reach between any two finite diagonal positions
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

theorem offset_lt_next {a r δ : O} (R : r<nextEps a) (B : δ<a) : r+δ<nextEps a :=
  (principal_of_eps (nextEps_isEps a)) R (B.trans (lt_nextEps a))

theorem tail_wall_le {a r : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+1) :
    ∀ δ<a,relativeWallIndex a (cutGrid a (r+δ))≤cutGrid a (r+δ)+a+1 := by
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
      have Abs : a+1+a=a+a := by
        rw [add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
      have Z := add_le_add_left (IH q (Order.lt_succ q) Q) a
      rw [add_assoc (cutGrid a (r+q)) a 1,add_assoc (cutGrid a (r+q)),Abs] at Z
      exact Z.trans (by rw [←add_assoc]; exact (lt_add_one _).le)
    · obtain ⟨q,Q,β,P,_,F,_⟩ := limit_index_aligned_last_power L
      have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
      have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
      have B' := Eq.trans_lt (offset_lt_next R B)
      have G := (principal_tail_after_wide_grid E P βA B' (IH q Q (Q.trans B))).2.1
      rw [Eq] at G
      rw [G,add_assoc]
      exact (add_le_add_iff_left _).2 (βA.le.trans (lt_add_one a).le)

theorem tail_limit_grid {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+1) (B : δ<a) (L : IsSuccLimit δ) :
    ∃ β,β=logend δ ∧ 0<β ∧ β<a ∧ relKappa a (cutGrid a (r+δ))=cutGrid a (r+δ) ∧
      relativeWallIndex a (cutGrid a (r+δ))=cutGrid a (r+δ)+β ∧
      ReachWall (rel1 a) (cutGrid a (r+δ)) (cutGrid a (r+δ)+β) := by
  obtain ⟨q,Q,β,P,Align,F,_⟩ := limit_index_aligned_last_power L
  have βA := ((Ordinal.right_le_opow β one_lt_omega0).trans (F ▸ le_add_self)).trans_lt B
  have Eq : (r+q)+(ω:O)^β=r+δ := by rw [add_assoc,←F]
  have G := principal_tail_after_wide_grid E P βA (Eq.trans_lt (offset_lt_next R B))
    (tail_wall_le E R Start q (Q.trans B))
  rw [Eq] at G
  obtain ⟨k,J⟩ := Align
  have F0 : δ=(ω:O)^β*(k+1) := by rw [F,J,mul_add_one]
  exact ⟨β,(logend_eq_of_last_power F0).symm,P,βA,G⟩

theorem tail_reach {a r δ : O} (E : IsEps a) (R : r<nextEps a)
    (Start : relativeWallIndex a (cutGrid a r)≤cutGrid a r+a+1)
    (P : 0<δ) (B : δ<a) :
    ReachWall (rel1 a) (cutGrid a (r+δ)) (cutGrid a (r+δ)+logend δ) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with Z|⟨t,rfl⟩|L
  · exact (P.ne' Z).elim
  · rw [Order.succ_eq_add_one,finite_logend_add_one,add_zero,cutGrid,←add_assoc,cutExp_succ]
    exact rel_isLh_succ_mul (one_lt_of_eps E).pos
  · obtain ⟨β,F,_,_,_,_,G⟩ := tail_limit_grid E R Start B L
    exact F ▸ G

theorem edge_bound {a : O} (E : IsEps a) (n : ℕ) :
    relativeWallIndex a (cutGrid a (a*(n:O)))≤cutGrid a (a*(n:O))+a+1 := by
  cases n with
  | zero => rw [Nat.cast_zero,mul_zero,zero_cut_wall E]
  | succ n =>
    change relativeWallIndex a (a*edge a (n+1))≤a*edge a (n+1)+a+1
    rw [(edge_carry E n).2.1,mul_add_one]
    exact le_self_add

theorem between_edges {a i j : O} (E : IsEps a) {n : ℕ}
    (L : edge a n< i) (U : i<edge a (n+1)) (J : i<j) :
    ¬rel1 a (a*i) (a*j) := by
  obtain ⟨δ,D⟩ := exists_add_of_le L.le
  have P : 0<δ := (add_lt_add_iff_left (edge a n)).1 ((add_zero _).trans_lt (L.trans_eq D))
  have B : δ<a := (add_lt_add_iff_left (edge a n)).1 (D.symm.trans_lt (U.trans_eq (edge_succ _ _)))
  have M : a*i=cutGrid a (a*(n:O)+δ) := by rw [D,edge,cutGrid,cutExp,cutExp,add_assoc]
  have H := tail_reach E (base_mul_lt E n) (edge_bound E n) P B
  rw [←M] at H
  intro F
  have V := H.2 F
  have K := (logend_le_self δ).trans_lt B
  exact ((add_lt_add_iff_left (a*i)).2 K).not_ge
    ((mul_add_one a i).symm.trans_le ((mul_le_mul_right (add_one_le_of_lt J) a).trans V))

#print axioms offset_lt_next
#print axioms tail_wall_le
#print axioms tail_limit_grid
#print axioms tail_reach
#print axioms edge_bound
#print axioms between_edges
end
end LogicUnity.CrossRepo.WilkenLocation
