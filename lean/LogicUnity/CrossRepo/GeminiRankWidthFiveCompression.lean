import LogicUnity.CrossRepo.BOCutSeries
import LogicUnity.CrossRepo.BOPathAboveBound
import LogicUnity.CrossRepo.BOPathPositionTape
import LogicUnity.CrossRepo.RankWidthArrowBound
import LogicUnity.CrossRepo.RawI1NativeCoverage
import LogicUnity.CrossRepo.RoadRankCSix
import LogicUnity.Lanes.AstraA7.BO

/-!
# Width-5 compression and unconditional lower bounds beyond `coreBound`

Roadmap Active 2, RANK (W), Components 4, 6, 8.

Prior repo bounds for `narrowSup 5` (A-R2401–A-R2403) gave `ε₀ ≤ narrowSup 5` unconditionally
and `ε₁ ≤ narrowSup 5` conditionally on `RankedTower` / `RankedFive` / `Bare.Available`.

This module establishes, completely unconditionally in ZFC (no `RankedTower`, `RankedFive`,
or `Bare.Available` hypothesis):
1. **General width-`n` successor & limit law (`n ≥ 5`)**: inflating by `Above.leaf = [nodeRow 0 3]`
   appends `nodeRow 0 (P.length + 1)` (length `5 ≤ n`), preserving `Valid`, `Stable`, `Width n`,
   and adding `+ 1` to rank. Hence `narrowRanks n` has no maximum,
   `α ∈ narrowRanks n → α + ω ≤ narrowSup n`, and `narrowSup n` is a limit ordinal for all `n ≥ 5`.
2. **Direct width-5 calibration to `coreBound`**: every `Floor.bare n` has `Width 5`,
   `Valid`, `Stable`, and `HasRankRaw (Floor.bare n) (partialSum gain n)` whose supremum is
   `coreBound`, giving `coreBound ≤ narrowSup 5` directly.
3. **Strict breakthrough past `coreBound` & unbounded width expansion**: every native starter
   `Stages.startTape k` has `Width 5`, `Valid`, `Stable`, and unconditional `Ranked`
   (`all_start_tapes_ranked k`), while its `k`-step `M`-chain reaches a row of width `2*k + 5`
   and step `k + 2`. For `k ≥ 2`, `coreBound ≤ startRank k`, yielding unconditionally:
   `ε₁ < coreBound < coreBound + ω ≤ startRank 2 + ω ≤ narrowSup 5`.
4. **6-point display & bare-width/start corollaries**: for every 6-point display `v` of any
   image system `T`, `coreBound < v 0` and `∀ k, startRank k < v 0`; for every
   `t : Bare.Available`, `coreBound < Bare.width t 5` and
   `coreBound < narrowSup 5 ≤ Bare.width t 5 ≤ Bare.start t 6`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthFiveCompression

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.CrossRepo
open RawBLPWellFormed RawStableFrontier RawMacroLeaves RawStablePrefixAccess
open RawFrozenSuffixCopy RawIsolatedProduct RawStableCopy ReflectionCompletion
open BOPath BOPath.Above BOPath.Above.Product BOPath.Interval BOPath.Projection
open RoadRankB RoadRankC RankWidth RankLinked
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. General successor closure and limit-ordinal law for `narrowRanks n` (`n ≥ 5`) -/

private theorem inflate_leaf_width {n : ℕ} (hn : 5 ≤ n) {P : Pat} (w : Width n P) :
    Width n (inflate P Above.leaf) := by
  intro r hr
  simp only [inflate, Lift, Above.leaf, List.map_cons, List.map_nil, List.mem_append,
    List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact w r hr
  · simp only [mapRow, nodeRow, ↓reduceIte, List.length_map, List.length_cons, List.length_nil]
    omega

/-- Inflating any valid stable tape of width `≤ n` (`n ≥ 5`) by `Above.leaf` preserves
`Valid`, `Stable`, and `Width n`, and adds `1` to its rank. -/
theorem narrowRanks_succ_closed {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ narrowRanks n) :
    α + 1 ∈ narrowRanks n := by
  rcases hα with ⟨P, v, s, w, r⟩
  refine ⟨inflate P Above.leaf, inflate_valid v leaf_solid.ok,
    stable_after_copy leaf_solid.ok leaf_solid.st v.starts s,
    inflate_leaf_width hn w,
    add_isolated v s leaf_solid.ok leaf_solid.iso r leaf_solid.rank⟩

theorem narrowRanks_add_nat {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ narrowRanks n) (m : ℕ) :
    α + (m : O) ∈ narrowRanks n := by
  induction m with
  | zero => simpa using hα
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact narrowRanks_succ_closed hn ih

theorem narrowRanks_lt_narrowSup {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ narrowRanks n) :
    α < narrowSup n :=
  (lt_add_one α).trans_le (le_csSup ⟨_, narrow_upper n⟩ (narrowRanks_succ_closed hn hα))

theorem narrowRanks_add_omega_le {n : ℕ} (hn : 5 ≤ n) {α : O} (hα : α ∈ narrowRanks n) :
    α + ω ≤ narrowSup n := by
  have hbdd : BddAbove (Set.range (fun m : ℕ => (m : O))) :=
    ⟨ω, by rintro _ ⟨m, rfl⟩; exact (Ordinal.natCast_lt_omega0 m).le⟩
  have heq : α + ω = ⨆ m : ℕ, α + (m : O) := by
    rw [← Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_add_right α).map_iSup hbdd
  rw [heq]
  exact Ordinal.iSup_le fun m =>
    le_csSup ⟨_, narrow_upper n⟩ (narrowRanks_add_nat hn hα m)

theorem narrowSup_isLimit {n : ℕ} (hn : 5 ≤ n) : Order.IsSuccLimit (narrowSup n) := by
  have hbase : (0 : O) ∈ narrowRanks n := by
    refine ⟨base, valid_iff_syntax.mpr (by decide), stable_of_local (by decide), ?_,
      .zero (by decide)⟩
    intro r hr
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (simp; omega)
  have hpos : (0 : O) < narrowSup n := narrowRanks_lt_narrowSup hn hbase
  rw [Ordinal.isSuccLimit_iff]
  refine ⟨hpos.ne', ?_⟩
  intro β hβ
  have hex : ∃ a ∈ narrowRanks n, β < a := by
    by_contra hall
    push Not at hall
    exact hβ.lt.not_ge (csSup_le ⟨0, hbase⟩ hall)
  obtain ⟨a, ha, hba⟩ := hex
  exact hβ.2 hba (narrowRanks_lt_narrowSup hn ha)

/-! ### 2. Unconditional ZFC bound `coreBound ≤ narrowSup 5` via `Floor.bare n` -/

theorem named_pairs_width (i k : ℕ) : Width 5 (Named.pairs i k) := by
  induction k with
  | zero =>
    intro r hr
    simp [Named.pairs] at hr
  | succ k ih =>
    intro r hr
    rw [Named.pairs, List.mem_append] at hr
    rcases hr with hr | hr
    · exact ih r hr
    · simp only [Named.pair, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [nodeRow]

theorem bare_width (n : ℕ) : Width 5 (Floor.bare n) := by
  intro r hr
  rw [Floor.bare, List.mem_append] at hr
  rcases hr with hr | hr
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · exact named_pairs_width 3 n r hr

theorem bare_mem_narrowRanks (n : ℕ) :
    BOCutSeries.partialSum BOCutSeries.gain n ∈ narrowRanks 5 :=
  ⟨Floor.bare n, (Two.bare_under n).2.1, (Two.bare_under n).2.2, bare_width n,
    BOCutSeries.stage_rank n⟩

theorem bo_series_eq_coreBound :
    (⨆ n, BOCutSeries.partialSum BOCutSeries.gain n) = coreBound :=
  hasRankRaw_unique BOCutSeries.bo_exact_series HeightWilkenTrace.rank_coreBound

/-- **Unconditional in ZFC:** `coreBound ≤ narrowSup 5`, directly from the width-5 family
`Floor.bare n`. -/
theorem coreBound_le_narrowSup_five : coreBound ≤ narrowSup 5 := by
  rw [← bo_series_eq_coreBound]
  exact Ordinal.iSup_le fun n => le_csSup ⟨_, narrow_upper 5⟩ (bare_mem_narrowRanks n)

/-! ### 3. Native starters `Stages.startTape k` have width 5 and push strictly past `coreBound` -/

theorem startTape_width (k : ℕ) : Width 5 (Stages.startTape k) := by
  intro r hr
  simp only [Stages.startTape, List.mem_append, List.mem_cons] at hr
  rcases hr with hr | rfl | hr
  · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · decide
  · simp only [Stages.pairs, List.mem_map] at hr
    rcases hr with ⟨m, _, rfl⟩
    simp [Stages.pair]

/-- The unique literal rank of `Stages.startTape k` (unconditional in ZFC via
`all_start_tapes_ranked`). -/
noncomputable def startRank (k : ℕ) : O :=
  Classical.choose (all_start_tapes_ranked k)

theorem startRank_spec (k : ℕ) : HasRankRaw (Stages.startTape k) (startRank k) :=
  Classical.choose_spec (all_start_tapes_ranked k)

theorem startRank_mem_narrowRanks (k : ℕ) : startRank k ∈ narrowRanks 5 :=
  ⟨Stages.startTape k, RawNativeFamilyBoundary.every_starter_valid k,
    RawI1NativeCoverage.native_start_stable k, startTape_width k, startRank_spec k⟩

theorem coreBound_le_startRank {k : ℕ} (hk : 2 ≤ k) : coreBound ≤ startRank k := by
  obtain ⟨β, hβ, rβ⟩ := Floor.bo_necessary k hk (startRank_spec k)
  rw [hasRankRaw_unique rβ HeightWilkenTrace.rank_coreBound] at hβ
  exact hβ

theorem startTape_prefix_succ (k : ℕ) : Stages.startTape k <+: Stages.startTape (k + 1) :=
  ⟨[Stages.pair 2 3 (4 + k)], by simp [Stages.startTape, Stages.pairs, List.range'_1_concat]⟩

theorem startRank_mono : Monotone startRank := by
  refine monotone_nat_of_le_succ fun k => ?_
  have v := RawNativeFamilyBoundary.every_starter_valid (k + 1)
  have s := RawI1NativeCoverage.native_start_stable (k + 1)
  have pre := startTape_prefix_succ k
  have hlen : 2 ≤ (Stages.startTape k).length :=
    (RawNativeFamilyBoundary.every_starter_valid k).base_len
  have reach := complete_prefix_reached v s ⟨_, startRank_spec (k + 1)⟩ hlen pre.length_le
  have htake : (Stages.startTape (k + 1)).take (Stages.startTape k).length = Stages.startTape k := by
    obtain ⟨D, e⟩ := pre
    rw [← e, List.take_left]
  rw [htake] at reach
  exact (RawRankCutCertificates.literal_rank_spectrum (startRank_spec (k + 1))).mp
    ⟨_, reach, startRank_spec k⟩

/-- **Unconditional in ZFC:** `coreBound < narrowSup 5` strictly. -/
theorem coreBound_lt_narrowSup_five : coreBound < narrowSup 5 :=
  (coreBound_le_startRank (k := 2) le_rfl).trans_lt
    (narrowRanks_lt_narrowSup le_rfl (startRank_mem_narrowRanks 2))

/-- **Unconditional in ZFC:** `coreBound + ω ≤ narrowSup 5`. -/
theorem coreBound_add_omega_le_narrowSup_five : coreBound + ω ≤ narrowSup 5 :=
  (add_le_add (coreBound_le_startRank (k := 2) le_rfl) le_rfl).trans
    (narrowRanks_add_omega_le le_rfl (startRank_mem_narrowRanks 2))

theorem epsilon_one_lt_coreBound : (ε_ (1 : O)) < coreBound := by
  have h1 : (1 : O) < coreBound := by
    have h0 : (0 : O) < coreBound := BOPath.Above.gain_pos
    have hlim : (ω : O) ^ coreBound = coreBound := core_power
    have hlt : (1 : O) < ω ^ coreBound :=
      one_lt_omega0.trans_le (Ordinal.left_le_opow ω h0)
    rwa [hlim] at hlt
  have hstep : (ε_ (1 : O)) < ε_ coreBound := epsilon_jump.normal.strictMono h1
  rwa [core_epsilon] at hstep

/-- **Unconditional in ZFC:** `ε₁ < narrowSup 5`, strictly improving A-R2403's conditional
`ε₁ ≤ narrowSup 5` without `RankedTower`, `RankedFive`, or `Bare.Available`. -/
theorem epsilon_one_lt_narrowSup_five : (ε_ (1 : O)) < narrowSup 5 :=
  epsilon_one_lt_coreBound.trans coreBound_lt_narrowSup_five

/-- Supremum of the unconditional native width-5 starter family. -/
noncomputable def nativeStartSup : O := ⨆ k : ℕ, startRank k

theorem nativeStartSup_le_narrowSup_five : nativeStartSup ≤ narrowSup 5 :=
  Ordinal.iSup_le fun k => le_csSup ⟨_, narrow_upper 5⟩ (startRank_mem_narrowRanks k)

/-- **Unbounded width expansion from width 5 (unconditional in ZFC):** for every `k : ℕ`,
`Stages.startTape k` is a valid, stable, ranked width-5 tape whose `k`-step `M`-chain reaches a
valid stable tape containing a row of length `2 * k + 5` and step `k + 2` with the same rank. -/
theorem startTape_unbounded_width_expansion (k : ℕ) :
    Valid (Stages.startTape k) ∧ Stable (Stages.startTape k) ∧ Width 5 (Stages.startTape k) ∧
    moves k (Stages.startTape k) = some (Stages.below k ++ [Stages.wide k]) ∧
    (Stages.wide k).1.length = 2 * k + 5 ∧ (Stages.wide k).2 = k + 2 ∧
    HasRankRaw (Stages.startTape k) (startRank k) ∧
    HasRankRaw (Stages.below k ++ [Stages.wide k]) (startRank k) := by
  obtain ⟨hm, hlen, hstep, hiff⟩ := Stages.terminal k
  exact ⟨RawNativeFamilyBoundary.every_starter_valid k,
    RawI1NativeCoverage.native_start_stable k,
    startTape_width k, hm, hlen, hstep, startRank_spec k, (hiff _).mp (startRank_spec k)⟩

/-! ### 4. Display, bare-width, and bare-start corollaries for `RoadRankB` -/

/-- Every 6-point display `v` of any image system `T` has `startRank k < v 0` for all `k`
(even though `Stages.startTape k` expands to width `2 * k + 5`) and `coreBound < v 0`. -/
theorem startRank_lt_six_display {T : ImageSys O} {v : Fin (5 + 1) → O}
    (d : Displays T v) (k : ℕ) : startRank k < v 0 :=
  (rank_le_calls (startRank_spec k)).trans_lt
    (narrow_calls d (by decide) (RawNativeFamilyBoundary.every_starter_valid k) (startTape_width k))

theorem coreBound_lt_six_display {T : ImageSys O} {v : Fin (5 + 1) → O}
    (d : Displays T v) : coreBound < v 0 := by
  have v2 := RawNativeFamilyBoundary.every_starter_valid 2
  have s2 := RawI1NativeCoverage.native_start_stable 2
  have v2' := inflate_valid v2 leaf_solid.ok
  have w2' := inflate_leaf_width le_rfl (startTape_width 2)
  have r2' := add_isolated v2 s2 leaf_solid.ok leaf_solid.iso (startRank_spec 2) leaf_solid.rank
  have hlt : coreBound < startRank 2 + 1 :=
    (coreBound_le_startRank (k := 2) le_rfl).trans_lt (lt_add_one _)
  exact hlt.trans ((rank_le_calls r2').trans_lt (narrow_calls d (by decide) v2' w2'))

theorem narrowSup_five_le_bare_width (t : Bare.Available) :
    narrowSup 5 ≤ Bare.width t 5 := by
  apply csSup_le'
  rintro a ⟨P, v, _, w, r⟩
  exact ((rank_le_calls r).trans_lt (narrow_width t (by decide) v w)).le

theorem coreBound_lt_bare_width_five (t : Bare.Available) :
    coreBound < Bare.width t 5 :=
  coreBound_lt_narrowSup_five.trans_le (narrowSup_five_le_bare_width t)

theorem coreBound_lt_bare_start_six (t : Bare.Available) :
    coreBound < Bare.start t 6 :=
  (coreBound_lt_bare_width_five t).trans_le (width_le_start t 5)

end LogicUnity.CrossRepo.GeminiRankWidthFiveCompression

#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowRanks_succ_closed
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowRanks_add_omega_le
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowSup_isLimit
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_le_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_add_omega_le_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.epsilon_one_lt_narrowSup_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startRank_mono
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startTape_unbounded_width_expansion
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startRank_lt_six_display
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_six_display
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowSup_five_le_bare_width
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_bare_width_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_bare_start_six
