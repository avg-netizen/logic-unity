import LogicUnity.Lanes.AstraA6.FirstLimitTrace
import LogicUnity.Lanes.AstraA6.BlockGainSteps
import LogicUnity.Lanes.AstraA6.PairGainCut

/-! Iterating a uniform first-limit gain gives a lower bound for full BO. -/

namespace LogicUnity.Lanes.AstraA6
open Ordinal Order LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA6
open PairGainCut BlockAmplification

/-- Every uniform positive-index rank gain contributes its ordinal product
with omega to a lower bound for an existing full BO rank. -/
theorem bo_rank_lower_of_uniform_gain {δ α : O} (hbo : HasRankRaw Named.bo α)
    (step : ∀ n : ℕ, 0 < n → ∀ {β γ : O},
      HasRankRaw (L n) β → HasRankRaw (L (n+1)) γ → β + δ ≤ γ) : δ * ω ≤ α := by
  choose ρ hle hρ using fun n => firstLimit_rank_of_bo uniformTrace hbo (Nat.succ_pos n)
  have gain (n : ℕ) : δ * (n : O) ≤ ρ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one]
      exact (add_le_add ih le_rfl).trans (step (n+1) (Nat.succ_pos n) (hρ n) (hρ (n+1)))
  rw [← iSup_mul_natCast]
  exact Ordinal.iSup_le fun n => (gain n).trans (hle n)

private theorem shiftedLimit_gain {n : ℕ} {β α : O} (hp : HasRankRaw (paired n) β)
    (hr : HasRankRaw (shiftedLimit n) α) : β + Operators.candidate * ω ^ (3 : O) ≤ α := by
  let R := PairMoves.history n
  let a := pairAddress n
  let Q := ((base ++ R) ++ gadget a) ++ []
  have paired_eq : paired n = base ++ R := paired_history n
  have ha : (base ++ R).length + 1 = a := paired_eq ▸ pairAddress_length n
  have eq : Q = gadgetPrefix n := by simp [Q, gadgetPrefix, gadget, a, paired_eq, List.append_assoc]
  have len : Q.length+1 = a+5 := by
    simp [Q,gadget,flatStart] at ha ⊢
    omega
  have bounded : BlockRowsBounded Q := eq.symm ▸ gadget_bounded n
  have hBase : base <+: Q := by
    exact (List.prefix_append base R).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have hloc : LocallyStable Q := by
    have hs : Stable Q := eq.symm ▸ gadget_stable n
    obtain ⟨S, e⟩ := hBase
    exact e ▸ locally_of_stable (e.symm ▸ hs) (blockRowsBounded_addresses (e.symm ▸ bounded))
  have hnode : HasRankRaw (Q ++ [nodeRow (a+2) (Q.length+1)]) α := by
    rwa [len,eq]
  have hbefore : HasRankRaw Q (β + Operators.candidate) := by
    simpa only [Q, List.append_nil] using rank_gadget ha (paired_eq ▸ paired_stable n) (paired_eq ▸ hp)
  have bound := gain_node_third (tail := []) ha hloc bounded hbefore hnode
  exact (add_le_add le_self_add le_rfl).trans bound

/-- Ranked successive positive BO pairs gain at least `Ξ·ω³`. -/
theorem pair_gain_omega3 {n : ℕ} (hn : 0 < n) {α : O} (h : HasRankRaw (paired (n+1)) α) :
    ∃ β, HasRankRaw (paired n) β ∧ β + Operators.candidate * ω ^ (3 : O) ≤ α := by
  obtain ⟨β,hβ,_⟩ := pair_gain n h
  obtain ⟨γ,hγα,hγ⟩ := pair_shifted_below n hn h
  exact ⟨β,hβ,(shiftedLimit_gain hβ hγ).trans hγα⟩

/-- Every rank of the original shifted leaf limit is at least `Ξ·ω³`. -/
theorem x5lim_lower_omega3 {α : O} (h : HasRankRaw X5lim α) :
    Operators.candidate * ω ^ (3 : O) ≤ α := by
  have bound := shiftedLimit_gain first_pair_rank (shiftedLimit_one.symm ▸ h)
  exact (le_add_left le_rfl).trans bound

/-- The uniform literal trace transfers the same gain to the first limits. -/
theorem ranked_firstLimits_gain_omega3 {n : ℕ} (hn : 0 < n) {β α : O}
    (hβ : HasRankRaw (L n) β) (hα : HasRankRaw (L (n+1)) α) :
    β + Operators.candidate * ω ^ (3 : O) ≤ α := by
  obtain ⟨γ,hγ,gain⟩ := pair_gain_omega3 hn
    ((paired_rank_iff_firstLimit uniformTrace (Nat.succ_pos n)).mpr hα)
  rwa [hasRankRaw_unique hγ ((paired_rank_iff_firstLimit uniformTrace hn).mpr hβ)] at gain

/-- Every existing rank of the original BO pattern is at least `Ξ·ω⁴`. -/
theorem bo_lower_omega4 {α : O} (h : HasRankRaw Named.bo α) :
    Operators.candidate * ω ^ (4 : O) ≤ α := by
  have pow_four : ω ^ (4 : O) = ω ^ (3 : O) * ω := by
    rw [show (4 : O) = ((4 : ℕ) : O) by norm_cast,
      show (3 : O) = ((3 : ℕ) : O) by norm_cast, opow_natCast, opow_natCast]
    rfl
  rw [pow_four, ← mul_assoc]
  exact bo_rank_lower_of_uniform_gain h (fun _ hn => ranked_firstLimits_gain_omega3 hn)

end LogicUnity.Lanes.AstraA6
