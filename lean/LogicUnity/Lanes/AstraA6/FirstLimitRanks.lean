import LogicUnity.Lanes.AstraA3.BO
import LogicUnity.Lanes.OpusA6.FirstLimit
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# The BO rank reduction of A-R49

The uniform row trace is an explicit hypothesis. The conclusions use the
original raw rank relation and reach all positive indices from an unbounded
subfamily by stable prefix extraction.
-/

namespace LogicUnity.Lanes.AstraA6
open Ordinal Order LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA3
open LogicUnity.Lanes.OpusA6

set_option autoImplicit false

/-- The uniform transient trace from A-R49, Theorem 49.1. -/
def UniformTrace : Prop :=
  ∀ n : ℕ, 0 < n → moves (3*n+4) (paired n) = some (L n)

private theorem rank_moves_iff {p q : Pat} {k : ℕ} {α : Ordinal.{0}}
    (hm : moves k p = some q) : HasRankRaw p α ↔ HasRankRaw q α := by
  induction k generalizing p with
  | zero => obtain rfl := Option.some.inj hm; exact Iff.rfl
  | succ k ih =>
    simp only [moves] at hm
    split at hm
    · next hc =>
      obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp hm
      rw [← ih he]
      constructor
      · intro hp
        cases hp with
        | zero h | del h _ | succ h _ | lim _ _ h _ _ => rw [hc] at h; cases h
        | trans _ h hr => exact Option.some.inj (h.symm.trans hz) ▸ hr
      · exact HasRankRaw.trans hc hz
    · contradiction

private theorem paired_prefix {i k : ℕ} (h : i ≤ k) : paired i <+: paired k := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    apply ih.trans
    unfold paired
    rw [Named.pairs, ← List.append_assoc]
    exact List.prefix_append ..

private theorem paired_rank_prefix {i k : ℕ} {α : Ordinal.{0}} (h : i ≤ k)
    (hr : HasRankRaw (paired k) α) : ∃ β ≤ α, HasRankRaw (paired i) β :=
  rank_prefix (paired_stable i) (by simp [paired_history, base]) hr (paired_prefix h)

/-- A finite transient trace preserves the exact rank in both directions. -/
theorem paired_rank_iff_firstLimit (trace : UniformTrace) {n : ℕ} (hn : 0 < n)
    {α : Ordinal.{0}} : HasRankRaw (paired n) α ↔ HasRankRaw (L n) α :=
  rank_moves_iff (trace n hn)

/-- A rank for full BO supplies a rank for every positive first limit. -/
theorem firstLimit_rank_of_bo (trace : UniformTrace) {α : Ordinal.{0}}
    (hbo : HasRankRaw Named.bo α) {n : ℕ} (hn : 0 < n) :
    ∃ β ≤ α, HasRankRaw (L n) β := by
  have he : E Named.bo (n+1) = some (paired (2^(n+1))) := Named.E_bo (n+1)
  obtain ⟨γ,hγα,hγ⟩ := below_E n Named.named_cases.1 he hbo
  have hp : n ≤ 2^(n+1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  obtain ⟨β,hβγ,hβ⟩ := paired_rank_prefix hp hγ
  exact ⟨β, hβγ.trans hγα, (paired_rank_iff_firstLimit trace hn).mp hβ⟩

/-- Rank existence on an unbounded subfamily supplies every positive index. -/
theorem firstLimit_rank_of_unbounded (trace : UniformTrace)
    (h : ∀ i : ℕ, ∃ n ≥ i, 0 < n ∧ ∃ β, HasRankRaw (L n) β) {i : ℕ} (hi : 0 < i) :
    ∃ β, HasRankRaw (L i) β := by
  obtain ⟨n,hin,hn,γ,hγ⟩ := h i
  obtain ⟨β,_,hβ⟩ := paired_rank_prefix hin ((paired_rank_iff_firstLimit trace hn).mpr hγ)
  exact ⟨β, (paired_rank_iff_firstLimit trace hi).mp hβ⟩

/-- If all positive first limits have ranks, their full supremum is the rank
of BO. The index in `ρ` starts at `L 1`. -/
theorem bo_rank_iSup_firstLimit (trace : UniformTrace) (ρ : ℕ → Ordinal.{0})
    (hρ : ∀ n, HasRankRaw (L (n+1)) (ρ n)) : HasRankRaw Named.bo (⨆ n, ρ n) := by
  let d (m : ℕ) := 2^(m+1)-1
  have hd (m : ℕ) : d m + 1 = 2^(m+1) := by
    dsimp [d]
    have : 0 < (2 : ℕ)^(m+1) := by positivity
    omega
  have hp (n : ℕ) : HasRankRaw (paired (n+1)) (ρ n) :=
    (paired_rank_iff_firstLimit trace (Nat.succ_pos n)).mpr (hρ n)
  have hdRank (m : ℕ) : HasRankRaw (paired (2^(m+1))) (ρ (d m)) := hd m ▸ hp (d m)
  have hsup : (⨆ m, ρ (d m)) = ⨆ n, ρ n := by
    apply le_antisymm (Ordinal.iSup_le fun m => Ordinal.le_iSup ρ (d m))
    apply Ordinal.iSup_le
    intro n
    have hle : n+1 ≤ 2^(n+1) := Nat.lt_two_pow_self.le
    obtain ⟨β,hβ,hRank⟩ := paired_rank_prefix hle (hdRank n)
    rw [hasRankRaw_unique hRank (hp n)] at hβ
    exact hβ.trans (Ordinal.le_iSup (fun m => ρ (d m)) n)
  rw [← hsup]
  exact HasRankRaw.lim (fun m => ρ (d m)) (fun m => paired (2^(m+1)))
    Named.named_cases.1 (fun m => Named.E_bo (m+1)) hdRank

/-- Full BO has a rank exactly when an unbounded subfamily of first limits does. -/
theorem bo_rank_iff_unbounded_firstLimits (trace : UniformTrace) :
    (∃ α, HasRankRaw Named.bo α) ↔ (∀ i : ℕ, ∃ n ≥ i, 0 < n ∧ ∃ β, HasRankRaw (L n) β) := by
  constructor
  · rintro ⟨α,hα⟩ i
    obtain ⟨β,_,hβ⟩ := firstLimit_rank_of_bo trace hα (Nat.succ_pos i)
    exact ⟨i+1, Nat.le_succ i, Nat.succ_pos i, β, hβ⟩
  · intro h
    choose ρ hρ using fun n => firstLimit_rank_of_unbounded trace h (Nat.succ_pos n)
    exact ⟨_, bo_rank_iSup_firstLimit trace ρ hρ⟩

/-- Each successive ranked first limit gains at least Xi. -/
theorem firstLimit_rank_gain (trace : UniformTrace) {n : ℕ} (hn : 0 < n)
    {α β : Ordinal.{0}} (hα : HasRankRaw (L n) α) (hβ : HasRankRaw (L (n+1)) β) :
    α + Operators.candidate ≤ β := by
  obtain ⟨γ,hγ,hgain⟩ := pair_gain n
    ((paired_rank_iff_firstLimit trace (Nat.succ_pos n)).mpr hβ)
  rwa [hasRankRaw_unique hγ ((paired_rank_iff_firstLimit trace hn).mpr hα)] at hgain

/-- The first limit has rank Xi without the uniform trace hypothesis. -/
theorem firstLimit_one_rank : HasRankRaw (L 1) Operators.candidate :=
  (rank_moves_iff first_limit_1).mp first_pair_rank

/-- Any rank of full BO has cofinality omega. -/
theorem bo_rank_cof (trace : UniformTrace) {α : Ordinal.{0}} (hα : HasRankRaw Named.bo α) :
    α.cof = Cardinal.aleph0 := by
  choose ρ _ hρ using fun n => firstLimit_rank_of_bo trace hα (Nat.succ_pos n)
  have hpos : 0 < Operators.candidate := zero_le.trans_lt old_bo_bound_lt_candidate
  have hmono : StrictMono ρ := strictMono_nat_of_lt_succ fun n =>
    (lt_add_of_pos_right (ρ n) hpos).trans_le
      (firstLimit_rank_gain trace (Nat.succ_pos n) (hρ n) (hρ (n+1)))
  rw [hasRankRaw_unique hα (bo_rank_iSup_firstLimit trace ρ hρ), Ordinal.cof_iSup hmono,
    Order.cof_nat]

end LogicUnity.Lanes.AstraA6
