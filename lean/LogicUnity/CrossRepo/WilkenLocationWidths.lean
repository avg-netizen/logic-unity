import LogicUnity.CrossRepo.WilkenLocationTail

/-!
# Exact nonterminal power caps after any positive finite diagonal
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

theorem edge_limit {a : O} (E : IsEps a) (n : ℕ) : IsSuccLimit (edge a (n+1)) := by
  rw [edge_succ]
  exact isSuccLimit_add _ (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)

theorem edge_strict {a : O} (E : IsEps a) : StrictMono (edge a) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [edge_succ]
  exact lt_add_of_pos_right _ (one_lt_of_eps E).pos

theorem edge_tail (a δ : O) (n : ℕ) : edge a n+δ=cutExp a (a*(n:O)+δ) := by
  rw [edge,cutExp,cutExp,add_assoc]

theorem after_diagonal {a u : O} {n : ℕ} (D : diagonalExp a≤u) (T : u<edge a (n+1)) :
    ∃ k : ℕ,∃ δ<a,u=edge a (k+1)+δ := by
  induction n with
  | zero => rw [edge_one] at T; exact (T.not_ge D).elim
  | succ n IH =>
    rcases lt_or_ge u (edge a (n+1)) with L|L
    · exact IH L
    obtain ⟨δ,G⟩ := exists_add_of_le L
    exact ⟨n,δ,(add_lt_add_iff_left _).1 (G.symm.trans_lt (T.trans_eq (edge_succ _ _))),G⟩

theorem tail_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) (n : ℕ) :
    ∀ δ<a, (ω:O)^(edge a (n+1)+δ)<muVal R a →
      powerCap R a (edge a (n+1)+δ)=a*(edge a (n+1)+δ+1) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨s,rfl⟩|L
    · rw [add_zero] at Q ⊢
      have H := (edge_carry E n).2.1
      exact ((nonterminal_limit_cap_exact hR AA E (edge_limit E n) Q).1
        ⟨edge a (n+1),H⟩).trans H
    · rw [Order.succ_eq_add_one,←add_assoc] at Q ⊢
      have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans Q
      rw [powerCap_succ hR AA E Q,IH s (Order.lt_succ _) ((Order.lt_succ _).trans B) U,
        mul_add_one a (edge a (n+1)+s+1)]
    · obtain ⟨β,_,BP,BA,_,G,_⟩ := tail_limit_grid E (base_mul_lt E (n+1))
        (edge_bound E (n+1)) B L
      have L0 := isSuccLimit_add (edge a (n+1)) L
      have D := nonterminal_limit_cap_exact hR AA E L0 Q
      rw [cutGrid,←edge_tail] at G
      have No : ¬∃ j,relativeWallIndex a (a*(edge a (n+1)+δ))=a*(j+1) := by
        rw [G]
        rintro ⟨j,J⟩
        have V : (a*(edge a (n+1)+δ)+β)%a=0 := by rw [J,mul_mod]
        rw [mul_add_mod_self,Ordinal.mod_eq_of_lt BA] at V
        exact BP.ne' V
      have C := D.2 No
      rw [C,G,add_assoc,(principal_of_eps E).add_eq_right BA,mul_add_one]

theorem width_between {R : Rows} (hR : presents (·≤2) false R)
    {a ζ : O} (AA : a<A) (E : IsEps a) {n : ℕ} (D : diagonalExp a≤ζ) (T : ζ<edge a (n+1))
    (N : (ω:O)^ζ<muVal R a) : powerWidthIdx R a ζ=ζ+1 := by
  obtain ⟨k,δ,B,rfl⟩ := after_diagonal D T
  exact mul_left_cancel₀ (one_lt_of_eps E).pos.ne' (tail_cap hR AA E k δ B N)

#print axioms edge_limit
#print axioms edge_strict
#print axioms edge_tail
#print axioms after_diagonal
#print axioms tail_cap
#print axioms width_between
end
end LogicUnity.CrossRepo.WilkenLocation
