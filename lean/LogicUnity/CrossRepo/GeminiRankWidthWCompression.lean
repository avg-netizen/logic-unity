import LogicUnity.CrossRepo.GeminiRankWidthW
import LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim
import LogicUnity.CrossRepo.DotRankWidthCompressionCriterion

/-!
# RANK (W): Depth-Profile Transfer, `lam` Depth Shift, and `PaidSim` Completeness

Target: `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active 1 (RANK `(W)`).

Builds on `GeminiRankWidthW`, `BOPathProjectionUniform`, `ClaudeRank2Linked`,
`DotRankWidthCompressionPaidSim`, and `DotRankWidthCompressionCriterion` without
duplicating their results:

1. **Depth & Profile Hierarchy and Unstable-to-Stable Transfer** (unconditional in ZFC):
   Defines `depthSup`, `allDepthSup`, `profileSup`, and `allProfileSup`, proves unconditional
   exhaustion and empty base cases, and establishes the width-independent depth transfer
   `allDepthSup d ≤ depthSup (4 * d) + ε₀` and profile transfer
   `allProfileSup d n ≤ profileSup (4 * d) (n + 4 * d) + ε₀`.
2. **Exact `lam` Depth Shift & Profile Preservation** (unconditional in ZFC):
   Proves `depth (lam P) (x + 3) = depth P x + 3` for all `x ≤ P.length`, yielding
   `Profile P d n → 6 ≤ n → Profile (lam P) (d + 3) n`.
3. **Soundness & Completeness of `PaidSim` and Unconditional `PaidCompression` Equivalence**
   (unconditional in ZFC):
   Proves `a ≤ b ↔ ∃ S, PaidSim S ∧ S P C` (and even with `StrictPaidSim`, requiring no
   post-paid cleanup `Reaches K D`), removes the `LinkedRanked` hypothesis from
   `DotRankWidthCompressionPaidSim.paid_compression_W` at the `linkedTop` level via
   `PaidCompression n ↔ linkedTop = linkedSup n`, and characterizes `StableReaches n`,
   `Reaches n`, `allNarrowSup n = allRankSup`, and `Saturated d n` via `PaidSim`.
4. **Display Calibration Consequences** (conditional on `t : Bare.Available`):
   Records `allProfileSup d n ≤ Bare.width t n` and `allRankSup = Bare.stage t → ∀ d n, ¬ Saturated d n`.
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthWCompression

open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.CrossRepo.BOPath.Interval
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawCallOrder RawLiteralReach RawMacroLeaves RawNumericLeaves RawRankCutCertificates
open RawAncestrySignatures RawStableFrontier RawPaidHeight
open BOPath BOPath.Above BOPath.Above.Product
open BOPath.Projection (depth depth_zero depth_pred Profile Profile.first Saturated
  stableSup stable_le stable_below valid_path stable_path all_spectrum stable_spectrum
  stable_extension bounded_if_gap shadow_add shadow_lt extend_stable)
open JointPinsFullDemandReduction (allRankSup)
open RoadRankB RoadRankC ClaudeRank2Linked ClaudeRank2Sum RankLinked
open DotRankWidthCompressionPaidSim DotRankWidthCompressionCriterion
open GeminiRankWidthW
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Depth and profile suprema hierarchy and unstable-to-stable transfer -/

/-- Maximum ancestry depth of a tape `P` over all positions `p ≤ P.length`. -/
def maxDepth (P : Pat) : ℕ :=
  (List.range (P.length + 1)).foldr (fun p m => max (depth P p) m) 0

private theorem le_foldr_max {l : List ℕ} {f : ℕ → ℕ} {x : ℕ} (hx : x ∈ l) :
    f x ≤ l.foldr (fun p m => max (f p) m) 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem depth_le_maxDepth {P : Pat} {p : ℕ} (hp : p ≤ P.length) :
    depth P p ≤ maxDepth P :=
  le_foldr_max (List.mem_range.mpr (Nat.lt_succ_of_le hp))

theorem profile_max (P : Pat) : Profile P (maxDepth P) (maxWidth P) :=
  ⟨fun _ hp => depth_le_maxDepth hp, fun _ hr => le_maxWidth hr⟩

/-- Ranks of valid *stable* tapes of ancestry depth at most `d`. -/
def depthRanks (d : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ Stable P ∧ (∀ p ≤ P.length, depth P p ≤ d) ∧ HasRankRaw P a}

/-- Supremum of the ranks of valid stable tapes of ancestry depth at most `d`. -/
noncomputable def depthSup (d : ℕ) : O := sSup (depthRanks d)

/-- Ranks of all valid tapes (not assumed `Stable`) of ancestry depth at most `d`. -/
def allDepthRanks (d : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ (∀ p ≤ P.length, depth P p ≤ d) ∧ HasRankRaw P a}

/-- Supremum of the ranks of all valid tapes of ancestry depth at most `d`. -/
noncomputable def allDepthSup (d : ℕ) : O := sSup (allDepthRanks d)

/-- Ranks of valid *stable* tapes with `Profile P d n`. -/
def profileRanks (d n : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ Stable P ∧ Profile P d n ∧ HasRankRaw P a}

/-- Supremum of the ranks of valid stable tapes with `Profile P d n`. -/
noncomputable def profileSup (d n : ℕ) : O := sSup (profileRanks d n)

/-- Ranks of all valid tapes (not assumed `Stable`) with `Profile P d n`. -/
def allProfileRanks (d n : ℕ) : Set O :=
  {a | ∃ P, Valid P ∧ Profile P d n ∧ HasRankRaw P a}

/-- Supremum of the ranks of all valid tapes with `Profile P d n`. -/
noncomputable def allProfileSup (d n : ℕ) : O := sSup (allProfileRanks d n)

theorem depth_upper (d : ℕ) : stableSup ∈ upperBounds (depthRanks d) := by
  rintro a ⟨P, v, st, _, r⟩
  exact stable_le v st r

theorem allDepth_upper (d : ℕ) : allRankSup ∈ upperBounds (allDepthRanks d) := by
  rintro a ⟨P, v, _, r⟩
  exact (all_spectrum.mp ⟨P, v, r⟩).le

theorem profile_upper (d n : ℕ) : stableSup ∈ upperBounds (profileRanks d n) := by
  rintro a ⟨P, v, st, _, r⟩
  exact stable_le v st r

theorem allProfile_upper (d n : ℕ) : allRankSup ∈ upperBounds (allProfileRanks d n) := by
  rintro a ⟨P, v, _, r⟩
  exact (all_spectrum.mp ⟨P, v, r⟩).le

theorem depthSup_le_stableSup (d : ℕ) : depthSup d ≤ stableSup :=
  csSup_le' (depth_upper d)

theorem allDepthSup_le_allRankSup (d : ℕ) : allDepthSup d ≤ allRankSup :=
  csSup_le' (allDepth_upper d)

theorem profileSup_le_depthSup (d n : ℕ) : profileSup d n ≤ depthSup d := by
  apply csSup_le'
  rintro a ⟨P, v, st, prof, r⟩
  exact le_csSup ⟨_, depth_upper d⟩ ⟨P, v, st, prof.chain, r⟩

theorem profileSup_le_narrowSup (d n : ℕ) : profileSup d n ≤ narrowSup n := by
  apply csSup_le'
  rintro a ⟨P, v, st, prof, r⟩
  exact le_csSup ⟨_, narrow_upper n⟩ ⟨P, v, st, prof.width, r⟩

theorem profileSup_le_allProfileSup (d n : ℕ) : profileSup d n ≤ allProfileSup d n := by
  apply csSup_le'
  rintro a ⟨P, v, _, prof, r⟩
  exact le_csSup ⟨_, allProfile_upper d n⟩ ⟨P, v, prof, r⟩

theorem allProfileSup_le_allDepthSup (d n : ℕ) : allProfileSup d n ≤ allDepthSup d := by
  apply csSup_le'
  rintro a ⟨P, v, prof, r⟩
  exact le_csSup ⟨_, allDepth_upper d⟩ ⟨P, v, prof.chain, r⟩

theorem allProfileSup_le_allNarrowSup (d n : ℕ) : allProfileSup d n ≤ allNarrowSup n := by
  apply csSup_le'
  rintro a ⟨P, v, prof, r⟩
  exact le_csSup ⟨_, allNarrow_upper n⟩ ⟨P, v, prof.width, r⟩

theorem depthSup_le_allDepthSup (d : ℕ) : depthSup d ≤ allDepthSup d := by
  apply csSup_le'
  rintro a ⟨P, v, _, hd, r⟩
  exact le_csSup ⟨_, allDepth_upper d⟩ ⟨P, v, hd, r⟩

theorem depthSup_mono : Monotone depthSup := by
  intro d₁ d₂ h
  apply csSup_le'
  rintro a ⟨P, v, st, hd, r⟩
  exact le_csSup ⟨_, depth_upper d₂⟩ ⟨P, v, st, fun p hp => (hd p hp).trans h, r⟩

theorem allDepthSup_mono : Monotone allDepthSup := by
  intro d₁ d₂ h
  apply csSup_le'
  rintro a ⟨P, v, hd, r⟩
  exact le_csSup ⟨_, allDepth_upper d₂⟩ ⟨P, v, fun p hp => (hd p hp).trans h, r⟩

theorem profileSup_mono {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    profileSup d₁ n₁ ≤ profileSup d₂ n₂ := by
  apply csSup_le'
  rintro a ⟨P, v, st, prof, r⟩
  exact le_csSup ⟨_, profile_upper d₂ n₂⟩
    ⟨P, v, st, ⟨fun p hp => (prof.chain p hp).trans hd, fun t ht => (prof.width t ht).trans hn⟩, r⟩

theorem allProfileSup_mono {d₁ d₂ n₁ n₂ : ℕ} (hd : d₁ ≤ d₂) (hn : n₁ ≤ n₂) :
    allProfileSup d₁ n₁ ≤ allProfileSup d₂ n₂ := by
  apply csSup_le'
  rintro a ⟨P, v, prof, r⟩
  exact le_csSup ⟨_, allProfile_upper d₂ n₂⟩
    ⟨P, v, ⟨fun p hp => (prof.chain p hp).trans hd, fun t ht => (prof.width t ht).trans hn⟩, r⟩

/-- Unconditional exhaustion of `depthSup d` by `profileSup d n`. -/
theorem depthSup_eq_iSup_profileSup (d : ℕ) : depthSup d = ⨆ n : ℕ, profileSup d n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P, v, st, hd, r⟩
    exact (le_csSup ⟨_, profile_upper d (maxWidth P)⟩
      ⟨P, v, st, ⟨hd, fun _ ht => le_maxWidth ht⟩, r⟩).trans
      (Ordinal.le_iSup (profileSup d) (maxWidth P))
  · exact Ordinal.iSup_le (profileSup_le_depthSup d)

/-- Unconditional exhaustion of `narrowSup n` by `profileSup d n`. -/
theorem narrowSup_eq_iSup_profileSup (n : ℕ) : narrowSup n = ⨆ d : ℕ, profileSup d n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P, v, st, hw, r⟩
    exact (le_csSup ⟨_, profile_upper (maxDepth P) n⟩
      ⟨P, v, st, ⟨fun _ hp => depth_le_maxDepth hp, hw⟩, r⟩).trans
      (Ordinal.le_iSup (fun d => profileSup d n) (maxDepth P))
  · exact Ordinal.iSup_le fun d => profileSup_le_narrowSup d n

/-- Unconditional exhaustion of `allDepthSup d` by `allProfileSup d n`. -/
theorem allDepthSup_eq_iSup_allProfileSup (d : ℕ) :
    allDepthSup d = ⨆ n : ℕ, allProfileSup d n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P, v, hd, r⟩
    exact (le_csSup ⟨_, allProfile_upper d (maxWidth P)⟩
      ⟨P, v, ⟨hd, fun _ ht => le_maxWidth ht⟩, r⟩).trans
      (Ordinal.le_iSup (allProfileSup d) (maxWidth P))
  · exact Ordinal.iSup_le (allProfileSup_le_allDepthSup d)

/-- Unconditional exhaustion of `allNarrowSup n` by `allProfileSup d n`. -/
theorem allNarrowSup_eq_iSup_allProfileSup (n : ℕ) :
    allNarrowSup n = ⨆ d : ℕ, allProfileSup d n := by
  apply le_antisymm
  · apply csSup_le'
    rintro a ⟨P, v, hw, r⟩
    exact (le_csSup ⟨_, allProfile_upper (maxDepth P) n⟩
      ⟨P, v, ⟨fun _ hp => depth_le_maxDepth hp, hw⟩, r⟩).trans
      (Ordinal.le_iSup (fun d => allProfileSup d n) (maxDepth P))
  · exact Ordinal.iSup_le fun d => allProfileSup_le_allNarrowSup d n

/-- Unconditional exhaustion of `stableSup` by `depthSup d`. -/
theorem stableSup_eq_iSup_depthSup : stableSup = ⨆ d : ℕ, depthSup d := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P, v, st, a, r⟩
    rw [value_eq r]
    exact (le_csSup ⟨_, depth_upper (maxDepth P)⟩
      ⟨P, v, st, fun _ hp => depth_le_maxDepth hp, r⟩).trans
      (Ordinal.le_iSup depthSup (maxDepth P))
  · exact Ordinal.iSup_le depthSup_le_stableSup

/-- Unconditional exhaustion of `allRankSup` by `allDepthSup d`. -/
theorem allRankSup_eq_iSup_allDepthSup : allRankSup = ⨆ d : ℕ, allDepthSup d := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    rintro ⟨P, v, h⟩
    exact (le_csSup ⟨_, allDepth_upper (maxDepth P)⟩
      ⟨P, v, fun _ hp => depth_le_maxDepth hp, Classical.choose_spec h⟩).trans
      (Ordinal.le_iSup allDepthSup (maxDepth P))
  · exact Ordinal.iSup_le allDepthSup_le_allRankSup

/-- Every valid tape has `depth P 2 = 2`. -/
theorem depth_two_of_valid {P : Pat} (v : Valid P) : depth P 2 = 2 := by
  obtain ⟨B, hB⟩ := v.starts
  have hlen : 2 ≤ P.length := by rw [← hB]; simp [base]
  have hp1 : predecessor P 1 = 0 := by
    unfold predecessor
    rw [← hB]
    simp [base, fromEnd]
  have hp2 : predecessor P 2 = 1 := by
    unfold predecessor
    rw [← hB]
    simp [base, fromEnd]
  rw [depth_pred v (by omega) hlen, hp2, depth_pred v (by omega) (by omega), hp1, depth_zero]

theorem allDepthRanks_lt_two_empty (hd : d < 2) : allDepthRanks d = ∅ := by
  ext a
  simp only [allDepthRanks, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
  intro P ⟨v, hch, _⟩
  obtain ⟨B, hB⟩ := v.starts
  have hlen : 2 ≤ P.length := by rw [← hB]; simp [base]
  have h2 := hch 2 hlen
  rw [depth_two_of_valid v] at h2
  omega

theorem depthRanks_lt_two_empty (hd : d < 2) : depthRanks d = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rw [← allDepthRanks_lt_two_empty hd]
  rintro a ⟨P, v, _, hch, r⟩
  exact ⟨P, v, hch, r⟩

theorem allProfileRanks_empty_of_lt (h : d < 2 ∨ n < 4) : allProfileRanks d n = ∅ := by
  apply Set.eq_empty_of_subset_empty
  rcases h with hd | hn
  · rw [← allDepthRanks_lt_two_empty hd]
    rintro a ⟨P, v, prof, r⟩
    exact ⟨P, v, prof.chain, r⟩
  · rw [← allNarrowRanks_lt_four_empty hn]
    rintro a ⟨P, v, prof, r⟩
    exact ⟨P, v, prof.width, r⟩

/-- **Unconditional unstable-to-stable profile transfer**: every valid ranked tape of profile
`(d, n)` has rank strictly below `profileSup (4 * d) (n + 4 * d) + ε₀`. -/
theorem allProfile_lt_profileSup_add_eps {P : Pat} {a : O} {d n : ℕ}
    (v : Valid P) (prof : Profile P d n) (r : HasRankRaw P a) :
    a < profileSup (4 * d) (n + 4 * d) + ε₀ := by
  have hcov : BOPath.Projection.CoversExits P (profileSup (4 * d) (n + 4 * d)) := by
    intro Q e b rb
    exact le_csSup ⟨_, profile_upper (4 * d) (n + 4 * d)⟩
      ⟨Q, valid_path v (literal_exit e), exit_stable v e, prof.first v e, rb⟩
  exact (shadow_add v r hcov).trans_lt ((isNormal_add_right _).strictMono (shadow_lt v))

/-- Unconditional profile transfer at the supremum level. -/
theorem allProfileSup_le_profileSup_add_eps (d n : ℕ) :
    allProfileSup d n ≤ profileSup (4 * d) (n + 4 * d) + ε₀ := by
  apply csSup_le'
  rintro a ⟨P, v, prof, r⟩
  exact (allProfile_lt_profileSup_add_eps v prof r).le

theorem allProfileSup_le_narrowSup_add_eps (d n : ℕ) :
    allProfileSup d n ≤ narrowSup (n + 4 * d) + ε₀ :=
  (allProfileSup_le_profileSup_add_eps d n).trans
    (add_le_add (profileSup_le_narrowSup (4 * d) (n + 4 * d)) le_rfl)

/-- **Unconditional width-independent depth transfer**: every valid ranked tape of depth at most
`d` has rank strictly below `depthSup (4 * d) + ε₀`, regardless of row width. -/
theorem allDepth_lt_depthSup_add_eps {P : Pat} {a : O} {d : ℕ}
    (v : Valid P) (hd : ∀ p ≤ P.length, depth P p ≤ d) (r : HasRankRaw P a) :
    a < depthSup (4 * d) + ε₀ := by
  have prof : Profile P d (maxWidth P) := ⟨hd, fun _ hr => le_maxWidth hr⟩
  exact (allProfile_lt_profileSup_add_eps v prof r).trans_le
    (add_le_add (profileSup_le_depthSup (4 * d) (maxWidth P + 4 * d)) le_rfl)

/-- Unconditional width-independent depth transfer at the supremum level. -/
theorem allDepthSup_le_depthSup_add_eps (d : ℕ) :
    allDepthSup d ≤ depthSup (4 * d) + ε₀ := by
  apply csSup_le'
  rintro a ⟨P, v, hd, r⟩
  exact (allDepth_lt_depthSup_add_eps v hd r).le

/-- Exact equivalence between `BOPath.Projection.Saturated d n` and `profileSup d n = stableSup`. -/
theorem saturated_iff_profileSup_eq (d n : ℕ) :
    Saturated d n ↔ profileSup d n = stableSup := by
  constructor
  · intro hsat
    apply le_antisymm ((profileSup_le_depthSup d n).trans (depthSup_le_stableSup d))
    by_contra! hlt
    obtain ⟨Q, y, v, st, prof, r, hlt'⟩ := hsat _ hlt
    exact hlt'.not_ge (le_csSup ⟨_, profile_upper d n⟩ ⟨Q, v, st, prof, r⟩)
  · intro heq x hx
    rw [← heq] at hx
    obtain ⟨y, ⟨Q, v, st, prof, r⟩, hxy⟩ := exists_lt_of_lt_csSup' hx
    exact ⟨Q, y, v, st, prof, r, hxy⟩

private theorem add_eps_le_stableSup_of_lt {x : O} (hx : x < stableSup) : x + ε₀ ≤ stableSup := by
  obtain ⟨P, v, st, r⟩ := stable_spectrum.mpr hx
  exact extend_stable v st r

/-- If unstable tapes of profile `(d, n)` exceed `stableSup`, then stable tapes of profile
`(4 * d, n + 4 * d)` are already cofinal in `stableSup`. -/
theorem stableSup_lt_allProfileSup_imp_saturated (h : stableSup < allProfileSup d n) :
    Saturated (4 * d) (n + 4 * d) := by
  rw [saturated_iff_profileSup_eq]
  apply le_antisymm ((profileSup_le_depthSup _ _).trans (depthSup_le_stableSup _))
  by_contra! hlt
  have hle : allProfileSup d n ≤ stableSup :=
    (allProfileSup_le_profileSup_add_eps d n).trans (add_eps_le_stableSup_of_lt hlt)
  exact h.not_ge hle

/-- If unstable tapes of depth `d` exceed `stableSup`, then stable tapes of depth `4 * d`
already reach `stableSup`. -/
theorem stableSup_lt_allDepthSup_imp_depthSup_eq (h : stableSup < allDepthSup d) :
    depthSup (4 * d) = stableSup := by
  apply le_antisymm (depthSup_le_stableSup _)
  by_contra! hlt
  have hle : allDepthSup d ≤ stableSup :=
    (allDepthSup_le_depthSup_add_eps d).trans (add_eps_le_stableSup_of_lt hlt)
  exact h.not_ge hle

/-- Unconditional depth counterpart of `allRankSup_eq_stableSup_of_narrowSup_lt`:
if every fixed stable depth stays strictly below `stableSup`, then `allRankSup = stableSup`. -/
theorem allRankSup_eq_stableSup_of_depthSup_lt (h : ∀ d, depthSup d < stableSup) :
    allRankSup = stableSup := by
  rcases stable_below.eq_or_lt with heq | hlt
  · exact heq.symm
  · obtain ⟨k, hsat⟩ := bounded_if_gap hlt
    have heq : profileSup (4 * k) (5 * k + 2) = stableSup :=
      (saturated_iff_profileSup_eq _ _).mp hsat
    have hle : stableSup ≤ depthSup (4 * k) := heq ▸ profileSup_le_depthSup _ _
    exact absurd (le_antisymm (depthSup_le_stableSup _) hle) (h (4 * k)).ne

theorem stableSup_lt_allRankSup_imp_exists_depthSup_eq (h : stableSup < allRankSup) :
    ∃ d, depthSup d = stableSup := by
  by_contra! hall
  have hlt : ∀ d, depthSup d < stableSup := fun d => lt_of_le_of_ne (depthSup_le_stableSup d) (hall d)
  exact h.ne' (allRankSup_eq_stableSup_of_depthSup_lt hlt)

/-! ### 2. Exact `lam` depth shift and profile preservation -/

/-- On the 3-row stem prefix of `lam P`, `depth (lam P) p = p`. -/
theorem depth_lam_stem {P : Pat} (v : Valid P) {p : ℕ} (hp : p ≤ 3) :
    depth (lam P) p = p := by
  have vl : Valid (lam P) := lam_valid v
  have hlen : 3 ≤ (lam P).length := by rw [lam_len]; omega
  have hp1 : predecessor (lam P) 1 = 0 := by
    unfold predecessor lam stem
    simp [base, Above.leaf, nodeRow, fromEnd]
  have hp2 : predecessor (lam P) 2 = 1 := by
    unfold predecessor lam stem
    simp [base, Above.leaf, nodeRow, fromEnd]
  have hp3 : predecessor (lam P) 3 = 2 := by
    unfold predecessor lam stem
    simp [base, Above.leaf, nodeRow, fromEnd]
  interval_cases p
  · exact depth_zero (lam P)
  · rw [depth_pred vl (by omega) (by omega), hp1, depth_zero]
  · rw [depth_pred vl (by omega) (by omega), hp2,
        depth_pred vl (by omega) (by omega), hp1, depth_zero]
  · rw [depth_pred vl (by omega) hlen, hp3,
        depth_pred vl (by omega) (by omega), hp2,
        depth_pred vl (by omega) (by omega), hp1, depth_zero]

/-- **Exact `lam` depth shift** (unconditional in ZFC): for every `x ≤ P.length`,
`depth (lam P) (x + 3) = depth P x + 3`. -/
theorem depth_lam_shift {P : Pat} (v : Valid P) {x : ℕ} (hx : x ≤ P.length) :
    depth (lam P) (x + 3) = depth P x + 3 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      simp only [Nat.zero_add, depth_zero]
      exact depth_lam_stem v le_rfl
    · have xpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hplt : predecessor P x < x := predecessor_lt v xpos hx
      have vl : Valid (lam P) := lam_valid v
      have hpred : predecessor (lam P) (x + 3) = predecessor P x + 3 := by
        have h := lam_pred v [] xpos hx
        simpa [ClaudeRank2Linked.up] using h
      have hfit : x + 3 ≤ (lam P).length := by rw [lam_len]; omega
      rw [depth_pred vl (by omega) hfit, hpred, ih _ hplt (hplt.le.trans hx),
          depth_pred v xpos hx]

/-- Unconditional depth bound under `lam`. -/
theorem lam_depth_bound {P : Pat} (v : Valid P) {d : ℕ}
    (hd : ∀ p ≤ P.length, depth P p ≤ d) :
    ∀ p ≤ (lam P).length, depth (lam P) p ≤ d + 3 := by
  intro p hp
  by_cases h3 : p ≤ 3
  · rw [depth_lam_stem v h3]; omega
  · obtain ⟨x, rfl⟩ : ∃ x, p = x + 3 := ⟨p - 3, by omega⟩
    have hx : x ≤ P.length := by rw [lam_len] at hp; omega
    rw [depth_lam_shift v hx]
    exact Nat.add_le_add_right (hd x hx) 3

/-- Unconditional profile preservation under `lam` for `6 ≤ n`. -/
theorem lam_profile {P : Pat} (v : Valid P) {d n : ℕ}
    (prof : Profile P d n) (six : 6 ≤ n) :
    Profile (lam P) (d + 3) n :=
  ⟨lam_depth_bound v prof.chain, lam_width six prof.width⟩

/-- Ranks of valid stable linked tapes with `Profile (stem ++ W) d n`. -/
def linkedProfileRanks (d n : ℕ) : Set O :=
  {a | ∃ W, Linked W ∧ Valid (stem ++ W) ∧ Stable (stem ++ W) ∧
    Profile (stem ++ W) d n ∧ HasRankRaw (stem ++ W) a}

/-- Supremum of `linkedProfileRanks d n`. -/
noncomputable def linkedProfileSup (d n : ℕ) : O := sSup (linkedProfileRanks d n)

/-- Under linked rank existence at profile `(d + 3, n)` (`6 ≤ n`), every stable tape of profile
`(d, n)` is dominated by a linked tape of profile `(d + 3, n)`. -/
theorem profileSup_le_linkedProfileSup {d n : ℕ} (six : 6 ≤ n)
    (H : ∀ W, Linked W → Valid (stem ++ W) → Stable (stem ++ W) →
      Profile (stem ++ W) (d + 3) n → Ranked (stem ++ W)) :
    profileSup d n ≤ linkedProfileSup (d + 3) n := by
  have bd : BddAbove (linkedProfileRanks (d + 3) n) :=
    ⟨stableSup, by rintro a ⟨W, _, v, st, _, r⟩; exact stable_le v st r⟩
  apply csSup_le'
  rintro a ⟨P, v, st, prof, r⟩
  obtain ⟨c, hc⟩ := H _ (lam_linked v) (lam_valid v) (lam_stable v st) (lam_profile v prof six)
  obtain ⟨b, bc, hb⟩ := le_lam v st hc
  rw [hasRankRaw_unique r hb]
  exact bc.trans (le_csSup bd ⟨_, lam_linked v, lam_valid v, lam_stable v st,
    lam_profile v prof six, hc⟩)

/-! ### 3. Soundness and completeness of `PaidSim` and unconditional `PaidCompression` -/

/-- Strict paid-path simulation (no post-paid `Reaches K D` cleanup step needed). -/
def StrictPaidSim (S : Pat → Pat → Prop) : Prop :=
  ∀ P C, S P C → ∀ Q, PaidEnd Q P → ∃ K, PaidEnd K C ∧ S Q K

theorem StrictPaidSim.toPaidSim {S : Pat → Pat → Prop} (h : StrictPaidSim S) : PaidSim S := by
  intro P C hS Q hQ
  obtain ⟨K, hK, hSK⟩ := h P C hS Q hQ
  exact ⟨K, K, hK, ReflTransGen.refl, hSK⟩

/-- The canonical rank-order relation on ranked tapes. -/
def rankLeRel (P C : Pat) : Prop :=
  ∃ a b, HasRankRaw P a ∧ HasRankRaw C b ∧ a ≤ b

/-- `rankLeRel` is a `StrictPaidSim` (and hence a `PaidSim`), unconditionally in ZFC. -/
theorem rankLeRel_strictPaidSim : StrictPaidSim rankLeRel := by
  intro P C ⟨a, b, R, T, hab⟩ Q hQ
  obtain ⟨w, W⟩ := paid_ranked_endpoint hQ ⟨a, R⟩
  have hwa : w < a := paid_strict R W hQ
  have hwb : w < b := hwa.trans_le hab
  rw [rank_weighted T] at hwb
  obtain ⟨K, hK⟩ := Ordinal.lt_iSup_iff.mp hwb
  have hle : w ≤ value K.1 := Order.lt_add_one_iff.mp hK
  obtain ⟨v, V⟩ := paid_ranked_endpoint K.property ⟨b, T⟩
  rw [value_eq V] at hle
  exact ⟨K.1, K.property, w, v, W, V, hle⟩

theorem rankLeRel_paidSim : PaidSim rankLeRel :=
  rankLeRel_strictPaidSim.toPaidSim

/-- **Exact soundness and completeness of `PaidSim`** (unconditional in ZFC):
for any two ranked tapes `P, C`, `a ≤ b` holds iff some `PaidSim` relates `P` to `C`. -/
theorem rank_le_iff_exists_paidSim {P C : Pat} {a b : O}
    (R : HasRankRaw P a) (T : HasRankRaw C b) :
    a ≤ b ↔ ∃ S, PaidSim S ∧ S P C :=
  ⟨fun hab => ⟨rankLeRel, rankLeRel_paidSim, a, b, R, T, hab⟩,
   fun ⟨_, hS, hPC⟩ => exact_rank_domination hS R T hPC⟩

/-- Even `StrictPaidSim` (without `Reaches K D` cleanup) is sound and complete. -/
theorem rank_le_iff_exists_strictPaidSim {P C : Pat} {a b : O}
    (R : HasRankRaw P a) (T : HasRankRaw C b) :
    a ≤ b ↔ ∃ S, StrictPaidSim S ∧ S P C :=
  ⟨fun hab => ⟨rankLeRel, rankLeRel_strictPaidSim, a, b, R, T, hab⟩,
   fun ⟨_, hS, hPC⟩ => exact_rank_domination hS.toPaidSim R T hPC⟩

/-- **Unconditional `PaidCompression` implies `linkedTop = linkedSup n`** (no `LinkedRanked`
assumption required). -/
theorem paidCompression_imp_linkedTop_eq {n : ℕ} (H : PaidCompression n) :
    linkedTop = linkedSup n := by
  apply le_antisymm _ (Ordinal.le_iSup linkedSup n)
  apply Ordinal.iSup_le
  intro m
  unfold linkedSup
  apply csSup_le'
  rintro a ⟨U, T, _⟩
  obtain ⟨V, b, S, Sv, W, HS, L⟩ := H U a T
  exact (exact_rank_domination HS T.rank Sv.rank L).trans (le_linkedSup ⟨V, Sv, W⟩)

/-- Every linked rank is strictly below `linkedTop`. -/
theorem tape_lt_linkedTop {U : Pat} {a : O} (T : Tape U a) : a < linkedTop := by
  let m := maxWidth U + 6
  have hm : 6 ≤ m := by omega
  have ha : a ∈ ranks m := ⟨U, T, fun r hr => (le_maxWidth hr).trans (by omega)⟩
  obtain ⟨c, hc, hac, _⟩ := next_eps hm ha
  exact hac.trans_le ((le_linkedSup hc).trans (Ordinal.le_iSup linkedSup m))

/-- **Exact unconditional equivalence**: `PaidCompression n ↔ linkedTop = linkedSup n`. -/
theorem paidCompression_iff_linkedTop_eq (n : ℕ) :
    PaidCompression n ↔ linkedTop = linkedSup n := by
  constructor
  · exact paidCompression_imp_linkedTop_eq
  · intro heq U a T
    have hlt : a < linkedSup n := heq ▸ tape_lt_linkedTop T
    obtain ⟨b, ⟨V, Sv, W⟩, hab⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨V, b, rankLeRel, Sv, W, rankLeRel_paidSim, a, b, T.rank, Sv.rank, hab.le⟩

/-- Unconditional `Compression n` (from `DotRankWidthCompressionCriterion`) also implies
`linkedTop = linkedSup n` without `LinkedRanked`. -/
theorem compression_imp_linkedTop_eq {n : ℕ} (h : 6 ≤ n) (K : Compression n) :
    linkedTop = linkedSup n :=
  le_antisymm (Ordinal.iSup_le (compression_linked h K)) (Ordinal.le_iSup linkedSup n)

/-- Paid-path compression of all valid stable tapes into width `n` stable tapes. -/
def StablePaidCompression (n : ℕ) : Prop :=
  ∀ P a, Valid P → Stable P → HasRankRaw P a →
    ∃ Q b S, Valid Q ∧ Stable Q ∧ (∀ r ∈ Q, r.1.length ≤ n) ∧
      HasRankRaw Q b ∧ PaidSim S ∧ S P Q

/-- Paid-path compression of all valid stable tapes into width `n` (not necessarily stable) tapes. -/
def StableToAllPaidCompression (n : ℕ) : Prop :=
  ∀ P a, Valid P → Stable P → HasRankRaw P a →
    ∃ Q b S, Valid Q ∧ (∀ r ∈ Q, r.1.length ≤ n) ∧
      HasRankRaw Q b ∧ PaidSim S ∧ S P Q

/-- Paid-path compression of all valid tapes into width `n` tapes. -/
def AllPaidCompression (n : ℕ) : Prop :=
  ∀ P a, Valid P → HasRankRaw P a →
    ∃ Q b S, Valid Q ∧ (∀ r ∈ Q, r.1.length ≤ n) ∧
      HasRankRaw Q b ∧ PaidSim S ∧ S P Q

/-- Paid-path compression of all valid stable tapes into profile `(d, n)` stable tapes. -/
def ProfilePaidCompression (d n : ℕ) : Prop :=
  ∀ P a, Valid P → Stable P → HasRankRaw P a →
    ∃ Q b S, Valid Q ∧ Stable Q ∧ Profile Q d n ∧
      HasRankRaw Q b ∧ PaidSim S ∧ S P Q

theorem stablePaidCompression_iff_stableReaches (n : ℕ) :
    StablePaidCompression n ↔ StableReaches n := by
  rw [stableReaches_iff_narrowSup_eq]
  constructor
  · intro H
    apply le_antisymm (narrow_le n)
    apply Ordinal.iSup_le
    rintro ⟨P, v, st, a, r⟩
    rw [value_eq r]
    obtain ⟨Q, b, S, vQ, stQ, wQ, rQ, hS, hPQ⟩ := H P a v st r
    exact (exact_rank_domination hS r rQ hPQ).trans
      (le_csSup ⟨_, narrow_upper n⟩ ⟨Q, vQ, stQ, wQ, rQ⟩)
  · intro heq P a v st r
    have hlt : a < narrowSup n := heq ▸ stable_spectrum.mp ⟨P, v, st, r⟩
    obtain ⟨b, ⟨Q, vQ, stQ, wQ, rQ⟩, hab⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨Q, b, rankLeRel, vQ, stQ, wQ, rQ, rankLeRel_paidSim, a, b, r, rQ, hab.le⟩

theorem stableToAllPaidCompression_iff_reaches (n : ℕ) :
    StableToAllPaidCompression n ↔ Reaches n := by
  rw [reaches_iff_stableSup_le_allNarrowSup]
  constructor
  · intro H
    apply Ordinal.iSup_le
    rintro ⟨P, v, st, a, r⟩
    rw [value_eq r]
    obtain ⟨Q, b, S, vQ, wQ, rQ, hS, hPQ⟩ := H P a v st r
    exact (exact_rank_domination hS r rQ hPQ).trans
      (le_csSup ⟨_, allNarrow_upper n⟩ ⟨Q, vQ, wQ, rQ⟩)
  · intro hle P a v st r
    have hlt : a < allNarrowSup n := (stable_spectrum.mp ⟨P, v, st, r⟩).trans_le hle
    obtain ⟨b, ⟨Q, vQ, wQ, rQ⟩, hab⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨Q, b, rankLeRel, vQ, wQ, rQ, rankLeRel_paidSim, a, b, r, rQ, hab.le⟩

theorem allPaidCompression_iff_allNarrowSup_eq (n : ℕ) :
    AllPaidCompression n ↔ allNarrowSup n = allRankSup := by
  constructor
  · intro H
    apply le_antisymm (allNarrowSup_le_allRankSup n)
    apply Ordinal.iSup_le
    rintro ⟨P, v, h⟩
    obtain ⟨Q, b, S, vQ, wQ, rQ, hS, hPQ⟩ := H P _ v (Classical.choose_spec h)
    exact (exact_rank_domination hS (Classical.choose_spec h) rQ hPQ).trans
      (le_csSup ⟨_, allNarrow_upper n⟩ ⟨Q, vQ, wQ, rQ⟩)
  · intro heq P a v r
    have hlt : a < allNarrowSup n := heq ▸ all_spectrum.mp ⟨P, v, r⟩
    obtain ⟨b, ⟨Q, vQ, wQ, rQ⟩, hab⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨Q, b, rankLeRel, vQ, wQ, rQ, rankLeRel_paidSim, a, b, r, rQ, hab.le⟩

theorem profilePaidCompression_iff_saturated (d n : ℕ) :
    ProfilePaidCompression d n ↔ Saturated d n := by
  rw [saturated_iff_profileSup_eq]
  constructor
  · intro H
    apply le_antisymm ((profileSup_le_depthSup d n).trans (depthSup_le_stableSup d))
    apply Ordinal.iSup_le
    rintro ⟨P, v, st, a, r⟩
    rw [value_eq r]
    obtain ⟨Q, b, S, vQ, stQ, profQ, rQ, hS, hPQ⟩ := H P a v st r
    exact (exact_rank_domination hS r rQ hPQ).trans
      (le_csSup ⟨_, profile_upper d n⟩ ⟨Q, vQ, stQ, profQ, rQ⟩)
  · intro heq P a v st r
    have hlt : a < profileSup d n := heq ▸ stable_spectrum.mp ⟨P, v, st, r⟩
    obtain ⟨b, ⟨Q, vQ, stQ, profQ, rQ⟩, hab⟩ := exists_lt_of_lt_csSup' hlt
    exact ⟨Q, b, rankLeRel, vQ, stQ, profQ, rQ, rankLeRel_paidSim, a, b, r, rQ, hab.le⟩

/-! ### 4. Display calibration consequences for profiles -/

theorem allProfileSup_le_bare_width (t : Bare.Available) (hn : 2 ≤ n) (d : ℕ) :
    allProfileSup d n ≤ Bare.width t n :=
  (allProfileSup_le_allNarrowSup d n).trans (allNarrowSup_le_bare_width t hn)

theorem profileSup_lt_stableSup_of_calibrated (t : Bare.Available)
    (hcal : allRankSup = Bare.stage t) (d n : ℕ) :
    profileSup d n < stableSup := by
  by_cases hn : 2 ≤ n
  · exact ((profileSup_le_allProfileSup d n).trans
      (allProfileSup_le_bare_width t hn d)).trans_lt
      ((calibrated_iff_bare_width_lt_stableSup t).mp hcal n)
  · have hemp := allProfileRanks_empty_of_lt (d := d) (n := n) (Or.inr (by omega))
    have hzero : allProfileSup d n = 0 := by simp [allProfileSup, hemp]
    have hpos : (0 : O) < stableSup := linkedTop_pos.trans_le linkedTop_le_stableSup
    exact ((profileSup_le_allProfileSup d n).trans_eq hzero).trans_lt hpos

theorem not_saturated_of_calibrated (t : Bare.Available)
    (hcal : allRankSup = Bare.stage t) (d n : ℕ) :
    ¬ Saturated d n := by
  rw [saturated_iff_profileSup_eq]
  exact (profileSup_lt_stableSup_of_calibrated t hcal d n).ne

end LogicUnity.CrossRepo.GeminiRankWidthWCompression

#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.depthSup_eq_iSup_profileSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.narrowSup_eq_iSup_profileSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_eq_iSup_depthSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allRankSup_eq_iSup_allDepthSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepthRanks_lt_two_empty
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allProfile_lt_profileSup_add_eps
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allProfileSup_le_profileSup_add_eps
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepth_lt_depthSup_add_eps
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allDepthSup_le_depthSup_add_eps
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.saturated_iff_profileSup_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_lt_allProfileSup_imp_saturated
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableSup_lt_allDepthSup_imp_depthSup_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allRankSup_eq_stableSup_of_depthSup_lt
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.depth_lam_shift
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.lam_profile
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.profileSup_le_linkedProfileSup
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.rankLeRel_strictPaidSim
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.rank_le_iff_exists_paidSim
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.rank_le_iff_exists_strictPaidSim
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.paidCompression_iff_linkedTop_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.compression_imp_linkedTop_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.stablePaidCompression_iff_stableReaches
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.stableToAllPaidCompression_iff_reaches
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.allPaidCompression_iff_allNarrowSup_eq
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.profilePaidCompression_iff_saturated
#print axioms LogicUnity.CrossRepo.GeminiRankWidthWCompression.not_saturated_of_calibrated
