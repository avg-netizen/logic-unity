import LogicUnity.Lanes.AstraA3.Foreign
import LogicUnity.Lanes.AstraA3.Range

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators PairMoves

theorem predicted_lt_candidate (d : ℕ) : predicted d < candidate :=
  (predicted_strict (Nat.lt_succ_self d)).trans_le (Ordinal.le_iSup predicted (d+1))

theorem candidate_epsilon : ω^candidate = candidate := by
  apply le_antisymm _ (right_le_opow _ one_lt_omega0)
  change ω^(⨆ d, predicted d) ≤ candidate
  rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun d => ((Domination.small_iff _).1
    (((Domination.small_iff _).2 (predicted_lt_candidate d)).pow)).le

/-- The strict comparison with the previous BO lower bound already holds
at the first complete pair. -/
theorem old_bo_bound_lt_candidate : ownerLimit*2+ω < candidate := by
  have hl : ownerLimit*2 < predicted 4 := four_scale_test.trans_le
    ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  have hw : ω < candidate := (Domination.small_iff _).1 (by simpa using Domination.sm_one.pow)
  have hp := isPrincipal_add_omega0_opow candidate
  rw [candidate_epsilon] at hp
  exact hp (hl.trans (predicted_lt_candidate 4)) hw

theorem first_pair_rank : HasRankRaw (paired 1) candidate := by
  have small : Domination.Small (ω^ω : O) := by simpa using Domination.sm_one.pow.pow
  have h := first_pair_exact
  have e : ω^ω+candidate = candidate := by
    nth_rw 1 [← candidate_epsilon]
    exact add_of_omega0_opow_le (((Domination.small_iff _).1 small).trans_eq candidate_epsilon.symm) le_rfl
      |>.trans candidate_epsilon
  rwa [e] at h

theorem shifted_foreign_prefix (n : ℕ) :
    let a := 5+2*n
    ((paired n ++ flatStart a) ++ [Foreign.foreign a]) <+:
      Relocation.copiedPrefix a (history n) ++ (history n).map (Relocation.shift a) := by
  let a := 5+2*n
  refine ⟨(Named.pairs 5 n).map (Relocation.shift a),?_⟩
  rw [paired_history]
  simp [Relocation.copiedPrefix,Relocation.anchor,Relocation.owner,Relocation.root,Relocation.child,
    Relocation.unitRow,Relocation.shift,flatStart,Foreign.foreign,history,Named.fourth,nodeRow,a,
    List.append_assoc,Nat.add_assoc]

/-- Each pair exposes the whole shifted Q′ after the previous pairs. -/
theorem pair_gain (n : ℕ) {α : O} (h : HasRankRaw (paired (n+1)) α) :
    ∃ β, HasRankRaw (paired n) β ∧ β+candidate ≤ α := by
  let a := 5+2*n
  let p := paired n
  have plen : p.length+1 = a := by rw [show p = base ++ history n from paired_history n]; exact (history_info n).1
  have pmin : 2 ≤ p.length := by simp [p,paired_history,base]
  have pf : p <+: paired (n+1) := by
    unfold p paired; rw [Named.pairs,← List.append_assoc]; exact List.prefix_append ..
  obtain ⟨β,_,hr⟩ := rank_prefix (paired_stable n) pmin h pf
  have hs := paired_history n ▸ paired_stable n
  have st : Stable ((p ++ flatStart a) ++ [Foreign.foreign a]) := by
    rw [show p = base ++ history n from paired_history n]
    exact stable_append_unsuitable (Foreign.flat_stable (history_info n).1 hs) (by simp [Foreign.foreign,suitable])
  obtain ⟨k₀,m₀,k₁,m₁⟩ := pair_moves n
  have trace : Below (p ++ childBlock a) (paired (n+1)) := by
    have steps := Foreign.foreign_moves (history_info n).1 hs
    rw [← paired_history n] at steps
    apply Below.comp (below_moves steps)
    apply Below.comp (below_prefix st (by simp [p,paired_history,base]) (shifted_foreign_prefix n))
    exact Below.comp (below_M k₁ m₁) (below_M k₀ m₀)
  obtain ⟨γ,hγ,hraw⟩ := trace h
  have H := rank_childBlock (history_info n).1 hs (paired_history n ▸ hr)
  rw [← paired_history n] at H
  exact ⟨β,hr,hasRankRaw_unique hraw H ▸ hγ⟩

theorem pairs_lower (n : ℕ) {α : O} (h : HasRankRaw (paired n) α) : candidate*n ≤ α := by
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    obtain ⟨β,hr,hle⟩ := pair_gain n h
    rw [Nat.cast_succ,mul_add_one]; exact (add_le_add (ih hr) le_rfl).trans hle

/-- A conditional rank bound for Qi's original BO pattern. -/
theorem bo_lower {α : O} (h : HasRankRaw Named.bo α) : candidate*ω ≤ α := by
  rw [← iSup_mul_natCast]
  apply Ordinal.iSup_le
  intro n
  obtain ⟨β,hβ,hp⟩ := below_E n Named.named_cases.1 (Named.E_bo (n+1)) h
  have hn : n ≤ 2^(n+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  exact (mul_le_mul_right (show (n : O) ≤ ((2^(n+1) : ℕ) : O) by exact_mod_cast hn) candidate).trans
    ((pairs_lower _ hp).trans hβ)

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.candidate_epsilon
#print axioms LogicUnity.Lanes.AstraA3.old_bo_bound_lt_candidate
#print axioms LogicUnity.Lanes.AstraA3.first_pair_rank
#print axioms LogicUnity.Lanes.AstraA3.pair_gain
#print axioms LogicUnity.Lanes.AstraA3.bo_lower
