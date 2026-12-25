import LogicUnity.CrossRepo.GeminiClosureILastCutHeads

/-!
# CLOSURE on I (Row 4): `Broken` Suitability, Completion-Escape Characterization,
# `Basic` Truncation, and Stabilization of Non-`Suitable` Single-High Rows in Class I

This module advances `BLOCKED-OPUS56.md` Row 4 (`CLOSURE on I`, `S = K`, components 3, 6, 9)
without deciding `S = K`. It builds directly on:
- `ImageCoreBlocks.Recurs.nonsuitable` (`ImageCoreCofinalCompletion.lean`),
- `ImageCorePosCollapseAndTruncation.fact_truncate_of_posCovers` and `refl_truncate_of_posCovers_ne`,
- `RoadClosureICofinal`, and
- `GeminiClosureILastCutHeads`.

## Main results

1. **Section 1 (`Broken` suitability & completion-escape characterization):**
   - `broken_suitable`, `broken_length_and_level`: unconditionally on any `Reg Ω` (no `CutLimit`,
     no `PosCoreI S`), every `Broken reg ys l` row is `Suitable (ys ++ [S]) l`, i.e.,
     `ys.length = 2 * l`, `2 ≤ l`, and `5 ≤ (ys ++ [S]).length`. (Direct corollary of
     `ImageCoreBlocks.Recurs.nonsuitable`.)
   - `BrokenEscapes`, `broken_of_brokenEscapes`, `broken_exists_iff_brokenEscapes`: under `PosCoreI S`
     (no `CutLimit` needed), `∃ ys l, Broken reg ys l` iff there is a recurring suitable row
     `ys ++ [S]` and a request `ReqAt (ys ++ [S]) l us` whose answers below `S` all fail to recur
     below `S`. Under `CutLimit S`, this characterizes `S < K` (`cutLimit_gap_iff_brokenEscapes`).
   - `noncore_changed_cofinal_suitable_broken`, `posCore_lastCut_changed_row_suitable_broken`:
     sharpen the `Broken` branch of `noncore_changed_cofinal_dichotomy` and
     `posCore_lastCut_changed_row` with `Suitable (ys ++ [S]) l`.

2. **Section 2 (`Basic` truncation via `PosCovers` & elimination of non-`Suitable` oscillation):**
   - `basic_truncate_of_posCovers`: for ANY `Fact (ys ++ [c]) l` (suitable or not), if
     `PosCovers a b`, `∀ x ∈ ys, x < a`, and `b ≤ c`, then `Basic (BelowR Fact b) b (ys ++ [b]) l`.
     Thus any failure `¬Fact (ys ++ [b]) l` is purely a `Suitable` completion failure at `b`.
   - `oscillates_suitable_of_posNext_lt`, `oscillates_basic_eventually_of_posNext_lt`:
     unconditionally (no `CutLimit`, no `PosCoreI S`), if `∀ x ∈ ys, x < u`, `(Set.Iio u).Countable`,
     `posNext u < S`, and `Fact (ys ++ [S]) l`, then `Oscillates reg ys l` forces
     `Suitable (ys ++ [S]) l` (`ys.length = 2 * l ∧ 2 ≤ l`), and `Basic (BelowR Fact z) z (ys ++ [z]) l`
     holds at every `z ∈ [posNext u, S]`.

3. **Section 3 (Unconditional stabilization of non-`Suitable` single-high rows & Class I):**
   - `single_high_nonSuitable_stabilizes`: unconditionally (no `CutLimit`, no `PosCoreI S`), if
     `∀ x ∈ ys, x < u`, `(Set.Iio u).Countable`, `posNext u < S`, and `¬Suitable (ys ++ [S]) l`,
     then `∃ t < S, ∀ z, t < z → z < S → (Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l)`.
   - `classI_single_high_nonSuitable_stabilizes`, `classI_oscillates_suitable`: in Class I
     (`stageJump reg = S`), the above holds for EVERY prefix `ys` with `∀ x ∈ ys, x < S`.
   - `limitLate_eq_at_S_of_nonSuitable`, `classI_limitLate_eq_at_S_nonSuitable`,
     `classI_limitLate_agrees_at_S_nonSuitable`, `classI_single_high_nonSuitable_disagreement_iff`:
     in Class I, for EVERY coherent late-signed ultrafilter `V` and EVERY non-`Suitable` single-high
     row `ys ++ [y]` (`∀ x ∈ ys, x < S`, `S ≤ y`), `LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l`.
     In particular, `ys ++ [S]` ALWAYS agrees with `LimitLate reg V`, and `ys ++ [y]` (`S ≤ y`)
     disagrees with `LimitLate reg V` iff `Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l` (a one-way gain).
-/

namespace LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open GeminiClosureIPosCoreLastCut DotIClosureRelativeReach
open RoadClosureICore RoadClosureIHead RoadClosureICofinal
open GeminiClosureILastCutHeads
open Filter

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-! ## Section 1: `Broken` suitability and completion-escape characterization -/

/-- Every `Broken` row is `Suitable` (unconditional on `Reg Ω`; direct corollary of
`ImageCoreBlocks.Recurs.nonsuitable`). -/
theorem broken_suitable {ys : List Ω} {l : ℕ} (b : Broken reg ys l) :
    Suitable (ys ++ [S]) l := by
  by_contra hns
  exact b.2 (b.1.nonsuitable hns)

/-- Explicit length and level bounds for any `Broken` row: `ys.length = 2 * l`, `2 ≤ l`,
and `5 ≤ (ys ++ [S]).length` (so no `l = 1` row or triple `[a, b, S]` can be `Broken`). -/
theorem broken_length_and_level {ys : List Ω} {l : ℕ} (b : Broken reg ys l) :
    ys.length = 2 * l ∧ 2 ≤ l ∧ 5 ≤ (ys ++ [S]).length := by
  have hs := broken_suitable reg b
  have hlen : ys.length + 1 = 2 * l + 1 := by simpa using hs.1
  have hl : 2 ≤ l := hs.2
  exact ⟨by omega, hl, by simp; omega⟩

/-- A recurring suitable row `ys ++ [S]` escapes completion at request `us` if every
answer `vs` below `S` fails to recur below `S`. -/
def BrokenEscapes (ys : List Ω) (l : ℕ) (us : List Ω) : Prop :=
  Recurs S ys l ∧ Suitable (ys ++ [S]) l ∧ ReqAt (ys ++ [S]) l us ∧
    ∀ vs, Answer (BelowR Fact S) (ys ++ [S]) l us vs →
      ¬Recurs S (expand ys us vs l) (l + us.length)

/-- Under `PosCoreI S`, any `BrokenEscapes` witness yields a `Broken` row. -/
theorem broken_of_brokenEscapes (c : PosCoreI S) {ys us : List Ω} {l : ℕ}
    (h : BrokenEscapes reg ys l us) : Broken reg ys l := by
  refine ⟨h.1, fun hf => ?_⟩
  obtain ⟨vs, hans, hfin⟩ := (fact_unfold (c := S) (by simp) hf).2 h.2.1 us h.2.2.1
  rw [final_eq (by simpa using h.2.1.1)] at hfin
  exact h.2.2.2 vs hans (recurs c hfin)

/-- **Completion-escape characterization of `Broken` (under `PosCoreI S`, no `CutLimit` needed).**
A broken row exists at `S` iff some recurring suitable row `ys ++ [S]` has a request `us`
whose answers below `S` all fail to recur below `S`. -/
theorem broken_exists_iff_brokenEscapes (c : PosCoreI S) :
    (∃ ys l, Broken reg ys l) ↔ ∃ ys l us, BrokenEscapes reg ys l us := by
  constructor
  · intro ⟨ys0, l0, hb0⟩
    by_contra! hno
    let G : Set (List Ω × ℕ) := {w | ∃ ys : List Ω, w.1 = ys ++ [S] ∧ Recurs S ys w.2}
    have hG : G ≤ Φ (BelowR Fact S) S G := by
      rintro ⟨_, m⟩ ⟨ys, rfl, hrec⟩
      refine ⟨by simp, hrec.basic, fun hs us hreq => ?_⟩
      have hne := hno ys m us
      unfold BrokenEscapes at hne
      push Not at hne
      obtain ⟨vs, hans, hrec'⟩ := hne hrec hs hreq
      exact ⟨vs, hans, expand ys us vs m, final_eq (by simpa using hs.1), hrec'⟩
    exact hb0.2 (coinduct S G hG (ys0 ++ [S], l0) ⟨ys0, rfl, hb0.1⟩)
  · rintro ⟨ys, l, us, hesc⟩
    exact ⟨ys, l, broken_of_brokenEscapes reg c hesc⟩

/-- Under `CutLimit S`, `S < K` iff there is a `BrokenEscapes` witness at `S`. -/
theorem cutLimit_gap_iff_brokenEscapes (v : CutLimit S) :
    S < K ↔ ∃ ys l us, BrokenEscapes reg ys l us :=
  (gap_iff_broken reg v).trans
    (broken_exists_iff_brokenEscapes reg (v.positive reg (signed_stage_cofinal reg)))

/-- Sharpened broken-vs-oscillating dichotomy for non-core heads: the `Broken` branch
always carries `Suitable (ys ++ [S]) l` (`ys.length = 2 * l ∧ 2 ≤ l`). -/
theorem noncore_changed_cofinal_suitable_broken (c : PosCoreI S) {F : Finset Ω} {p y : Ω}
    {ys : List Ω} {l : ℕ} (N : ¬PosCoreI p) (pS : p < S) (yS : S ≤ y)
    (yhd : ys.head? = some p) (low_ys : ∀ x ∈ ys, x < S)
    (hcof : ∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g (ys ++ [y]) l p) :
    (¬Fact (ys ++ [S]) l ∧ Broken reg ys l ∧ Suitable (ys ++ [S]) l ∧ EscapeAt S p) ∨
    (Fact (ys ++ [S]) l ∧ Oscillates reg ys l) := by
  rcases noncore_changed_cofinal_dichotomy reg c N pS yS yhd low_ys hcof with
    ⟨hnf, hb, hesc⟩ | ⟨hf, hosc⟩
  · exact .inl ⟨hnf, hb, broken_suitable reg hb, hesc⟩
  · exact .inr ⟨hf, hosc⟩

/-- Sharpened `posCore_lastCut_changed_row`: in the non-core `Broken` sub-branch,
`Suitable (ys ++ [S]) l` holds automatically. -/
theorem posCore_lastCut_changed_row_suitable_broken {a : Ω} (s : LastCut a S) (c : PosCoreI S)
    (n : S < K) :
    ∃ b F xs l p, a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      (∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x) ∧
      a ≤ p ∧ p < S ∧
      (∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g xs l p) ∧
      ((PosCoreI p ∧ p < stageJump reg) ∨
        (¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
          (∀ q < S, PosCoreI q → q < posNext p) ∧
          ∃ ys y, xs = ys ++ [y] ∧ ys.head? = some p ∧ l + 1 ≤ ys.length ∧
            (∀ x ∈ ys, x < posNext p) ∧ (∀ x ∈ ys, x < S) ∧ S ≤ y ∧
            (Fact xs l ↔ Fact (ys ++ [S]) l) ∧
            ((¬Fact (ys ++ [S]) l ∧ Broken reg ys l ∧ Suitable (ys ++ [S]) l ∧ EscapeAt S p) ∨
              (Fact (ys ++ [S]) l ∧ Oscillates reg ys l)))) := by
  obtain ⟨b, F, xs, l, p, ab, bS, cov, bF, lo, no, ap, pS, hcof, hbr⟩ :=
    posCore_lastCut_changed_row reg s c n
  refine ⟨b, F, xs, l, p, ab, bS, cov, bF, lo, no, ap, pS, hcof, ?_⟩
  rcases hbr with hcore | ⟨npc, hpp, hjs, hq, ys, y, rfl, yhd, ylen, hpn, hS, yS, hatS, hdich⟩
  · exact .inl hcore
  · refine .inr ⟨npc, hpp, hjs, hq, ys, y, rfl, yhd, ylen, hpn, hS, yS, hatS, ?_⟩
    rcases hdich with ⟨hnf, hb, hesc⟩ | ⟨hf, hosc⟩
    · exact .inl ⟨hnf, hb, broken_suitable reg hb, hesc⟩
    · exact .inr ⟨hf, hosc⟩

/-! ## Section 2: `Basic` truncation via `PosCovers` and elimination of non-`Suitable` oscillation -/

/-- **Unconditional `Basic` truncation via `PosCovers` (for BOTH suitable and non-suitable rows).**
If `PosCovers a b`, `Fact (ys ++ [c]) l`, `∀ x ∈ ys, x < a`, and `b ≤ c`, then
`Basic (BelowR Fact b) b (ys ++ [b]) l`. Hence any failure `¬Fact (ys ++ [b]) l` is purely
a `Suitable` completion failure at `b`, never a shape, reflection, or `l = 3` pointer failure. -/
theorem basic_truncate_of_posCovers {a b c : Ω} (hcov : PosCovers a b)
    {ys : List Ω} {l : ℕ} (hf : Fact (ys ++ [c]) l)
    (hlt : ∀ x ∈ ys, x < a) (hbc : b ≤ c) :
    Basic (BelowR Fact b) b (ys ++ [b]) l := by
  have hab : a ≤ b := le_of_posCovers hcov
  have hsh := fact_shape hf
  have hbasic := (fact_unfold (c := c) (by simp) hf).1
  have hys_ne : ys ≠ [] := by
    rintro rfl
    have h1 := hsh.2.1
    have h2 := hsh.2.2
    simp at h2
    omega
  have hsh' : ShapedFacts.Shape (ys ++ [b]) l :=
    shape_smaller hsh fun x hx => (hlt x hx).trans_le hab
  have hrefl' : Refl (BelowR Fact b) (ys ++ [b]).dropLast b l := by
    rw [List.dropLast_concat]
    have hrefl := hbasic.2.1
    rw [List.dropLast_concat] at hrefl
    exact refl_truncate_of_posCovers_ne hys_ne hcov hbc hlt hrefl
  have hptr' : l = 3 → (ys ++ [b]).length = 6 →
      ShapedFacts.Shape ((ys ++ [b]).drop 3) 1 ∧
        Refl (BelowR Fact b) ((ys ++ [b]).drop 3).dropLast b 1 := by
    intro hl3 hlen6
    have hys_len : ys.length = 5 := by simp at hlen6; omega
    have hlen6_c : (ys ++ [c]).length = 6 := by simp [hys_len]
    have hptr := hbasic.2.2 hl3 hlen6_c
    rw [List.drop_append_of_le_length (by omega : 3 ≤ ys.length)] at hptr ⊢
    rw [List.dropLast_concat] at hptr ⊢
    have hdrop3_ne : ys.drop 3 ≠ [] := by
      intro hemp
      have := congrArg List.length hemp
      simp [hys_len] at this
    have hdrop3_lt : ∀ x ∈ ys.drop 3, x < a := fun x hx => hlt x (List.mem_of_mem_drop hx)
    exact ⟨shape_smaller hptr.1 fun x hx => (hdrop3_lt x hx).trans_le hab,
      refl_truncate_of_posCovers_ne hdrop3_ne hcov hbc hdrop3_lt hptr.2⟩
  exact ⟨hsh', hrefl', hptr'⟩

/-- Convenience wrapper around `ImageCorePosCollapseAndTruncation.fact_truncate_of_posCovers`
in `ys ++ [c]` form. -/
theorem fact_truncate_append_of_posCovers {a b c : Ω} (hcov : PosCovers a b)
    {ys : List Ω} {l : ℕ} (hf : Fact (ys ++ [c]) l)
    (hns : ¬Suitable (ys ++ [b]) l) (hlt : ∀ x ∈ ys, x < a) (hbc : b ≤ c) :
    Fact (ys ++ [b]) l := by
  have hns_c : ¬Suitable (ys ++ [c]) l := by
    unfold Suitable at hns ⊢
    simpa using hns
  have htr := fact_truncate_of_posCovers hcov hf hns_c (by simpa using hlt) (by simp)
    (by simpa using hbc)
  simpa using htr

/-- **Unconditional `Basic` persistence below `S` (no `CutLimit`, no `PosCoreI S`).**
If `∀ x ∈ ys, x < u`, `(Set.Iio u).Countable`, `posNext u < S`, and `Fact (ys ++ [S]) l`,
then `Basic (BelowR Fact z) z (ys ++ [z]) l` holds for every `z ∈ [posNext u, S]`. -/
theorem oscillates_basic_eventually_of_posNext_lt {u : Ω} {ys : List Ω} {l : ℕ}
    (hlt : ∀ x ∈ ys, x < u) (cu : (Set.Iio u).Countable)
    (hf : Fact (ys ++ [S]) l) {z : Ω} (hz_lo : posNext u ≤ z) (hz_hi : z ≤ S) :
    Basic (BelowR Fact z) z (ys ++ [z]) l :=
  basic_truncate_of_posCovers
    (posCovers_mono_right hz_lo (posNext_spec reg cu).2.1) hf hlt hz_hi

/-- **Elimination of non-`Suitable` oscillation (no `CutLimit`, no `PosCoreI S`).**
If `∀ x ∈ ys, x < u`, `(Set.Iio u).Countable`, `posNext u < S`, `Fact (ys ++ [S]) l`,
and `Oscillates reg ys l`, then `Suitable (ys ++ [S]) l` (`ys.length = 2 * l ∧ 2 ≤ l`). -/
theorem oscillates_suitable_of_posNext_lt {u : Ω} {ys : List Ω} {l : ℕ}
    (hlt : ∀ x ∈ ys, x < u) (cu : (Set.Iio u).Countable) (hpS : posNext u < S)
    (hf : Fact (ys ++ [S]) l) (hosc : Oscillates reg ys l) :
    Suitable (ys ++ [S]) l := by
  by_contra hns
  obtain ⟨z, hlo, hhi, hnf⟩ := hosc.2 (posNext u) hpS
  have hcov : PosCovers u z := posCovers_mono_right hlo.le (posNext_spec reg cu).2.1
  have hns_z : ¬Suitable (ys ++ [z]) l := by
    unfold Suitable at hns ⊢
    simpa using hns
  exact hnf (fact_truncate_append_of_posCovers hcov hf hns_z hlt hhi.le)

/-! ## Section 3: Unconditional stabilization of non-`Suitable` single-high rows & Class I -/

/-- **Unconditional stabilization of non-`Suitable` single-high rows (no `CutLimit`, no `PosCoreI S`).**
If `∀ x ∈ ys, x < u`, `(Set.Iio u).Countable`, `posNext u < S`, and `¬Suitable (ys ++ [S]) l`,
then `Fact (ys ++ [z]) l` eventually stabilizes to `Fact (ys ++ [S]) l` for all `z` close enough to `S`. -/
theorem single_high_nonSuitable_stabilizes {u : Ω} {ys : List Ω} {l : ℕ}
    (hlt : ∀ x ∈ ys, x < u) (cu : (Set.Iio u).Countable) (hpS : posNext u < S)
    (hns : ¬Suitable (ys ++ [S]) l) :
    ∃ t < S, ∀ z, t < z → z < S → (Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l) := by
  classical
  by_cases hf : Fact (ys ++ [S]) l
  · refine ⟨posNext u, hpS, fun z hlo hhi => iff_of_true ?_ hf⟩
    have hcov : PosCovers u z := posCovers_mono_right hlo.le (posNext_spec reg cu).2.1
    have hns_z : ¬Suitable (ys ++ [z]) l := by
      unfold Suitable at hns ⊢
      simpa using hns
    exact fact_truncate_append_of_posCovers hcov hf hns_z hlt hhi.le
  · have hnr : ¬Recurs S ys l := fun hr => hf (hr.nonsuitable hns)
    unfold Recurs at hnr
    push Not at hnr
    obtain ⟨G, hGS, hno⟩ := hnr
    by_cases hne : G.Nonempty
    · refine ⟨G.max' hne, hGS _ (G.max'_mem hne), fun z hlo hhi => iff_of_false ?_ hf⟩
      exact hno z hhi fun x hx => (G.le_max' x hx).trans_lt hlo
    · refine ⟨O, botI_lt_stageOneI reg, fun z _ hhi => iff_of_false ?_ hf⟩
      exact hno z hhi fun x hx => (hne ⟨x, hx⟩).elim

/-- In Class I (`stageJump reg = S`), every finite list `ys` below `S` admits a strict upper bound
`u < S` with `posNext u < S`. -/
theorem classI_exists_posNext_lt (j : stageJump reg = S) {ys : List Ω}
    (hlow : ∀ x ∈ ys, x < S) :
    ∃ u < S, (∀ x ∈ ys, x < u) ∧ (Set.Iio u).Countable ∧ posNext u < S := by
  classical
  have low2 := (stageJump_eq_stageOneI_iff reg).mp j
  have c : PosCoreI S :=
    (posCoreI_stageOneI_iff_forall_posNext_le reg).mpr fun z hz => (low2 z hz).le
  by_cases hne : ys.toFinset.Nonempty
  · let m := ys.toFinset.max' hne
    have hmS : m < S := hlow m (List.mem_toFinset.mp (ys.toFinset.max'_mem hne))
    have hstep_lt : stepUp reg m < S := by
      rcases lt_or_ge (stepUp reg m) S with h | h
      · exact h
      · exfalso
        have hcov : m ⋖ S := by
          refine ⟨hmS, fun z hmz hzS => ?_⟩
          exact (cov_step reg m).2 hmz (hzS.trans_le h)
        exact posCoreI_not_covBy reg c hcov
    refine ⟨stepUp reg m, hstep_lt, fun x hx => ?_, countable_below reg hstep_lt,
      low2 (stepUp reg m) hstep_lt⟩
    exact (ys.toFinset.le_max' x (List.mem_toFinset.mpr hx)).trans_lt (cov_step reg m).1
  · refine ⟨O, botI_lt_stageOneI reg, fun x hx => (hne ⟨x, List.mem_toFinset.mpr hx⟩).elim,
      Iio_botI_countable reg, low2 O (botI_lt_stageOneI reg)⟩

/-- **Class I stabilization of ALL non-`Suitable` single-high rows (no `CutLimit` needed).**
In Class I (`stageJump reg = S`), for ANY prefix `ys < S` with `¬Suitable (ys ++ [S]) l`,
`Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l` holds for all `z` sufficiently close to `S`. -/
theorem classI_single_high_nonSuitable_stabilizes (j : stageJump reg = S)
    {ys : List Ω} {l : ℕ} (hlow : ∀ x ∈ ys, x < S) (hns : ¬Suitable (ys ++ [S]) l) :
    ∃ t < S, ∀ z, t < z → z < S → (Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l) := by
  obtain ⟨u, _, hlt, cu, hpS⟩ := classI_exists_posNext_lt reg j hlow
  exact single_high_nonSuitable_stabilizes reg hlt cu hpS hns

/-- **Class I elimination of non-`Suitable` oscillation (no `CutLimit` needed).**
In Class I (`stageJump reg = S`), any oscillating row `ys ++ [S]` with `Fact (ys ++ [S]) l`
must be `Suitable (ys ++ [S]) l` (`ys.length = 2 * l ∧ 2 ≤ l`). -/
theorem classI_oscillates_suitable (j : stageJump reg = S)
    {ys : List Ω} {l : ℕ} (hf : Fact (ys ++ [S]) l) (hosc : Oscillates reg ys l) :
    Suitable (ys ++ [S]) l := by
  obtain ⟨u, _, hlt, cu, hpS⟩ := classI_exists_posNext_lt reg j hosc.1.below
  exact oscillates_suitable_of_posNext_lt reg hlt cu hpS hf hosc

/-- For EVERY coherent late-signed ultrafilter `V` and every non-`Suitable` single-high row
`ys ++ [y]` (`ys < u`, `posNext u < S`, `S ≤ y`), `LimitLate reg V (ys ++ [y]) l` equals
`Fact (ys ++ [S]) l` (unconditional — no `CutLimit`, no `PosCoreI S`). -/
theorem limitLate_eq_at_S_of_nonSuitable {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V)
    {u y : Ω} {ys : List Ω} {l : ℕ}
    (hlt : ∀ x ∈ ys, x < u) (cu : (Set.Iio u).Countable) (hpS : posNext u < S)
    (hns : ¬Suitable (ys ++ [S]) l) (yS : S ≤ y) :
    LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l := by
  classical
  have huS : u < S := (posNext_spec reg cu).1.trans_lt hpS
  have hlow : ∀ x ∈ ys, x < S := fun x hx => (hlt x hx).trans huS
  obtain ⟨t, htS, hstab⟩ := single_high_nonSuitable_stabilizes reg hlt cu hpS hns
  have hev : ∀ᶠ g in V.toFilter,
      (Fact ((ys ++ [y]).map (low reg g)) l ↔ Fact (ys ++ [S]) l) := by
    refine (hV (ys ++ [y]).toFinset t htS).mono fun g hg => ?_
    have hys_map : ys.map (low reg g) = ys :=
      (List.map_congr_left (g := id) fun x ix => if_pos (hlow x ix)).trans (List.map_id _)
    rw [List.map_append, hys_map, List.map_singleton, low, if_neg yS.not_gt]
    have hyF : y ∈ (ys ++ [y]).toFinset := List.mem_toFinset.mpr (by simp)
    exact hstab (g y) (hg.2 y hyF yS).1 (hg.2 y hyF yS).2
  constructor
  · intro hlim
    obtain ⟨g, hiff, hfg⟩ := (hev.and hlim).exists
    exact hiff.mp hfg
  · intro hf
    exact hev.mono fun g hiff => hiff.mpr hf

/-- **Class I ultrafilter limit for ALL non-`Suitable` single-high rows (no `CutLimit` needed).**
In Class I (`stageJump reg = S`), for EVERY coherent late-signed ultrafilter `V` and EVERY
non-`Suitable` single-high row `ys ++ [y]` (`∀ x ∈ ys, x < S`, `S ≤ y`),
`LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l`. -/
theorem classI_limitLate_eq_at_S_nonSuitable (j : stageJump reg = S)
    {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V)
    {y : Ω} {ys : List Ω} {l : ℕ}
    (hlow : ∀ x ∈ ys, x < S) (hns : ¬Suitable (ys ++ [S]) l) (yS : S ≤ y) :
    LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l := by
  obtain ⟨u, _, hlt, cu, hpS⟩ := classI_exists_posNext_lt reg j hlow
  exact limitLate_eq_at_S_of_nonSuitable reg hV hlt cu hpS hns yS

/-- In Class I, EVERY coherent late-signed ultrafilter `V` agrees with `Fact` on EVERY
non-`Suitable` row ending at `S` (`ys ++ [S]` with `∀ x ∈ ys, x < S`). -/
theorem classI_limitLate_agrees_at_S_nonSuitable (j : stageJump reg = S)
    {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V)
    {ys : List Ω} {l : ℕ} (hlow : ∀ x ∈ ys, x < S) (hns : ¬Suitable (ys ++ [S]) l) :
    LimitLate reg V (ys ++ [S]) l ↔ Fact (ys ++ [S]) l :=
  classI_limitLate_eq_at_S_nonSuitable reg j hV hlow hns le_rfl

/-- **Class I exact characterization of non-`Suitable` single-high disagreement.**
In Class I (`stageJump reg = S`), for EVERY coherent late-signed ultrafilter `V` and EVERY
non-`Suitable` single-high row `ys ++ [y]` (`∀ x ∈ ys, x < S`, `S ≤ y`):
1. Forward preservation ALWAYS holds: `Fact (ys ++ [y]) l → LimitLate reg V (ys ++ [y]) l`.
2. Disagreement `¬(LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [y]) l)` holds iff
   `Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l` (a one-way gain independent of `V`). -/
theorem classI_single_high_nonSuitable_disagreement_iff (j : stageJump reg = S)
    {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V)
    {y : Ω} {ys : List Ω} {l : ℕ}
    (hlow : ∀ x ∈ ys, x < S) (hns : ¬Suitable (ys ++ [S]) l) (yS : S ≤ y) :
    (Fact (ys ++ [y]) l → LimitLate reg V (ys ++ [y]) l) ∧
    (¬(LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [y]) l) ↔
      Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l) := by
  have low2 := (stageJump_eq_stageOneI_iff reg).mp j
  have c : PosCoreI S :=
    (posCoreI_stageOneI_iff_forall_posNext_le reg).mpr fun z hz => (low2 z hz).le
  have hlim := classI_limitLate_eq_at_S_nonSuitable reg j hV hlow hns yS
  have hdown : Fact (ys ++ [y]) l → Fact (ys ++ [S]) l := fun hf => by
    have hns_y : ¬Suitable (ys ++ [y]) l := by
      unfold Suitable at hns ⊢
      simpa using hns
    have htr := fact_truncate_to_posCoreI c hf hns_y (by simpa using hlow) (by simp)
      (by simpa using yS)
    simpa using htr
  refine ⟨fun hf => hlim.mpr (hdown hf), ?_⟩
  rw [hlim]
  constructor
  · intro hne
    by_cases hS : Fact (ys ++ [S]) l
    · exact ⟨hS, fun hy => hne (iff_of_true hS hy)⟩
    · exact absurd (iff_of_false hS fun hy => hS (hdown hy)) hne
  · rintro ⟨hS, hny⟩ hiff
    exact hny (hiff.mp hS)

#print axioms broken_suitable
#print axioms broken_length_and_level
#print axioms broken_of_brokenEscapes
#print axioms broken_exists_iff_brokenEscapes
#print axioms cutLimit_gap_iff_brokenEscapes
#print axioms noncore_changed_cofinal_suitable_broken
#print axioms posCore_lastCut_changed_row_suitable_broken
#print axioms basic_truncate_of_posCovers
#print axioms fact_truncate_append_of_posCovers
#print axioms oscillates_basic_eventually_of_posNext_lt
#print axioms oscillates_suitable_of_posNext_lt
#print axioms single_high_nonSuitable_stabilizes
#print axioms classI_exists_posNext_lt
#print axioms classI_single_high_nonSuitable_stabilizes
#print axioms classI_oscillates_suitable
#print axioms limitLate_eq_at_S_of_nonSuitable
#print axioms classI_limitLate_eq_at_S_nonSuitable
#print axioms classI_limitLate_agrees_at_S_nonSuitable
#print axioms classI_single_high_nonSuitable_disagreement_iff

end LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable
