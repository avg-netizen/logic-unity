# CLOSURE on I (Row 4): `Broken` Suitability, Completion-Escape Characterization, `Basic` Truncation, and Stabilization of Non-`Suitable` Single-High Rows in Class I

- **Date:** 2026-12-24 21:51 CST
- **Target:** `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md`, Row 4 (`CLOSURE on I`, `S = K`, components 3, 6, 9), extending `RoadClosureICofinal` and `GeminiClosureILastCutHeads`.
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2146-gemini-closure-i-broken-suitable.md`
- **Deliverable Lean file:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIBrokenSuitable.lean` (module `LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable`)
- **Verification command:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIBrokenSuitable.lean` (exit 0, zero warnings, zero `sorry`, zero `native_decide`, standard axioms only).

---

## 1. Honest Scope Statement

This note and Lean file do **not** decide `S = K` (`stageOneI reg = leastCoreI reg`) in Class I, Class II, or Class III.

What is proved here is a structural narrowing of the remaining obstructions to `S = K` (both with and without `CutLimit S`), reusing and explicitly crediting two key existing repo lemmas:
- `ImageCoreBlocks.Recurs.nonsuitable` (`ImageCoreCofinalCompletion.lean`), which already establishes that `Recurs d xs l ∧ ¬Suitable (xs ++ [d]) l → Fact (xs ++ [d]) l`;
- `ImageCorePosCollapseAndTruncation.fact_truncate_of_posCovers` and `refl_truncate_of_posCovers_ne` (`ImageCorePosCollapseAndTruncation.lean`), which already establish non-`Suitable` `Fact` truncation and `Refl` descent under `PosCovers`.

Two important scope subtleties are stated plainly:
1. In Class I (`stageJump reg = S`) without `CutLimit S`, for a non-`Suitable` single-high row `ys ++ [y]` with `∀ x ∈ ys, x < S` and `S ≤ y`, we prove `LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l` for **every** coherent late-signed ultrafilter `V`.
   - When `y = S` (or whenever `Fact (ys ++ [y]) l ↔ Fact (ys ++ [S]) l`), non-`Suitable` rows are **completely eliminated** as disagreements or oscillators.
   - When `S < y` and `ys` has a positive-core head `p < S` (without `CutLimit S`), a non-`Suitable` single-high row `ys ++ [y]` still cannot flip from `True` to `False`, but **can** disagree with `LimitLate reg V` if and only if `Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l` (a uniform one-way gain, independent of `V`).
2. `broken_exists_iff_brokenEscapes` requires `PosCoreI S` (no `CutLimit S`), while `cutLimit_gap_iff_brokenEscapes` connects `BrokenEscapes` to `S < K` via `RoadClosureICofinal.gap_iff_broken` under `CutLimit S`.

---

## 2. Graded Summary of Results

Every theorem below is **Lean-checked** in `LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable` (no `sorry`, no `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

### Section 1: `Broken` Suitability & Completion-Escape Characterization

| Theorem | Grade | Hypotheses | Statement / Significance |
|---|---|---|---|
| `broken_suitable` | **Lean-checked** | None (any `Reg Ω`) | `Broken reg ys l → Suitable (ys ++ [S]) l`. Direct corollary of `ImageCoreBlocks.Recurs.nonsuitable`. |
| `broken_length_and_level` | **Lean-checked** | None (any `Reg Ω`) | `Broken reg ys l → ys.length = 2 * l ∧ 2 ≤ l ∧ 5 ≤ (ys ++ [S]).length`. No `l = 1` row or triple `[a, b, S]` can be `Broken`. |
| `broken_of_brokenEscapes` | **Lean-checked** | `PosCoreI S` | Any `BrokenEscapes reg ys l us` witness (a recurring suitable `ys ++ [S]` and `ReqAt (ys ++ [S]) l us` whose answers below `S` all fail to recur below `S`) yields `Broken reg ys l`. |
| `broken_exists_iff_brokenEscapes` | **Lean-checked** | `PosCoreI S` (no `CutLimit`) | `(∃ ys l, Broken reg ys l) ↔ ∃ ys l us, BrokenEscapes reg ys l us`. Proved via `SubtleOmega.coinduct S` on `{w | ∃ ys, w.1 = ys ++ [S] ∧ Recurs S ys w.2}`. |
| `cutLimit_gap_iff_brokenEscapes` | **Lean-checked** | `CutLimit S` | `S < K ↔ ∃ ys l us, BrokenEscapes reg ys l us`. |
| `noncore_changed_cofinal_suitable_broken` | **Lean-checked** | `PosCoreI S` | Sharpens `GeminiClosureILastCutHeads.noncore_changed_cofinal_dichotomy` so the `Broken` branch carries `Suitable (ys ++ [S]) l`. |
| `posCore_lastCut_changed_row_suitable_broken` | **Lean-checked** | `LastCut a S`, `PosCoreI S`, `S < K` | Sharpens `GeminiClosureILastCutHeads.posCore_lastCut_changed_row` with `Suitable (ys ++ [S]) l` in the non-core `Broken` sub-branch. |

### Section 2: `Basic` Truncation via `PosCovers` & Elimination of Non-`Suitable` Oscillation

| Theorem | Grade | Hypotheses | Statement / Significance |
|---|---|---|---|
| `basic_truncate_of_posCovers` | **Lean-checked** | None (any `Reg Ω`) | For **any** `Fact (ys ++ [c]) l` (suitable or not), `PosCovers a b`, `∀ x ∈ ys, x < a`, and `b ≤ c` imply `Basic (BelowR Fact b) b (ys ++ [b]) l`. Any failure `¬Fact (ys ++ [b]) l` is purely a `Suitable` completion failure at `b`, never a shape, reflection, or `l = 3` pointer failure. |
| `fact_truncate_append_of_posCovers` | **Lean-checked** | None (any `Reg Ω`) | Convenience `ys ++ [c]` wrapper around `ImageCorePosCollapseAndTruncation.fact_truncate_of_posCovers`. |
| `oscillates_basic_eventually_of_posNext_lt` | **Lean-checked** | `(Set.Iio u).Countable`, `∀ x ∈ ys, x < u`, `Fact (ys ++ [S]) l` | For every `z ∈ [posNext u, S]`, `Basic (BelowR Fact z) z (ys ++ [z]) l` holds. |
| `oscillates_suitable_of_posNext_lt` | **Lean-checked** | `(Set.Iio u).Countable`, `∀ x ∈ ys, x < u`, `posNext u < S` (no `CutLimit`, no `PosCoreI S`) | `Fact (ys ++ [S]) l → Oscillates reg ys l → Suitable (ys ++ [S]) l`. Eliminates non-`Suitable` oscillation below any `u` with `posNext u < S`. |

### Section 3: Unconditional Stabilization of Non-`Suitable` Single-High Rows & Class I Consequences

| Theorem | Grade | Hypotheses | Statement / Significance |
|---|---|---|---|
| `single_high_nonSuitable_stabilizes` | **Lean-checked** | `(Set.Iio u).Countable`, `∀ x ∈ ys, x < u`, `posNext u < S`, `¬Suitable (ys ++ [S]) l` | `∃ t < S, ∀ z, t < z → z < S → (Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l)`. Unconditional (no `CutLimit`, no `PosCoreI S`). |
| `classI_exists_posNext_lt` | **Lean-checked** | `stageJump reg = S`, `∀ x ∈ ys, x < S` | Every finite prefix `ys < S` in Class I admits a strict upper bound `u < S` with `(Set.Iio u).Countable` and `posNext u < S` (using `posCoreI_not_covBy` on `stepUp reg (max ys)`). |
| `classI_single_high_nonSuitable_stabilizes` | **Lean-checked** | `stageJump reg = S`, `∀ x ∈ ys, x < S`, `¬Suitable (ys ++ [S]) l` | `∃ t < S, ∀ z, t < z → z < S → (Fact (ys ++ [z]) l ↔ Fact (ys ++ [S]) l)`. |
| `classI_oscillates_suitable` | **Lean-checked** | `stageJump reg = S` | `Fact (ys ++ [S]) l → Oscillates reg ys l → Suitable (ys ++ [S]) l`. |
| `limitLate_eq_at_S_of_nonSuitable` | **Lean-checked** | `LateCoherent reg V`, `(Set.Iio u).Countable`, `∀ x ∈ ys, x < u`, `posNext u < S`, `¬Suitable (ys ++ [S]) l`, `S ≤ y` | `LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l`. |
| `classI_limitLate_eq_at_S_nonSuitable` | **Lean-checked** | `stageJump reg = S`, `LateCoherent reg V`, `∀ x ∈ ys, x < S`, `¬Suitable (ys ++ [S]) l`, `S ≤ y` | `LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [S]) l`. |
| `classI_limitLate_agrees_at_S_nonSuitable` | **Lean-checked** | `stageJump reg = S`, `LateCoherent reg V`, `∀ x ∈ ys, x < S`, `¬Suitable (ys ++ [S]) l` | `LimitLate reg V (ys ++ [S]) l ↔ Fact (ys ++ [S]) l`. |
| `classI_single_high_nonSuitable_disagreement_iff` | **Lean-checked** | `stageJump reg = S`, `LateCoherent reg V`, `∀ x ∈ ys, x < S`, `¬Suitable (ys ++ [S]) l`, `S ≤ y` | (1) `Fact (ys ++ [y]) l → LimitLate reg V (ys ++ [y]) l` (forward preservation always holds); (2) `¬(LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [y]) l) ↔ Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l`. |

---

## 3. What Remains Open for Row 4 (`CLOSURE on I`)

1. **Part 1 (`CutLimit S`):** Refuting `∃ ys l us, BrokenEscapes reg ys l us` (equivalently, showing every `ReqAt (ys ++ [S]) l us` on a recurring suitable row `ys ++ [S]` admits a recurring answer below `S`, or constructing a counterexample where a suitable row escapes completion at `S`).
2. **Part 3 (`LastCut a S` + `PosCoreI S`):**
   - In Class I (`stageJump reg = S`), deciding whether a coherent late-signed ultrafilter `V` agrees with `Fact` on positive-core-headed rows `< S`: the remaining potential disagreements are (a) multi-high rows (`≥ 2` entries `≥ S`), (b) `Suitable` single-high rows, and (c) non-`Suitable` single-high rows with `S < y` exhibiting a one-way gain `Fact (ys ++ [S]) l ∧ ¬Fact (ys ++ [y]) l`.
   - In Class II (`stageJump reg < S`), deciding the non-core `posNext (posNext p) = S` branch (where `Broken` is now pinned to `Suitable`, while `Oscillates` on prefixes with `posNext u = S` remains open without `CutLimit`).
3. **Part 2 (`¬PosCoreI S`, Class III):** Unchanged; remains open.

---

## 4. Verbatim `#print axioms` Output

Run command:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIBrokenSuitable.lean
```

Output:
```text
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.broken_suitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.broken_length_and_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.broken_of_brokenEscapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.broken_exists_iff_brokenEscapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.cutLimit_gap_iff_brokenEscapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.noncore_changed_cofinal_suitable_broken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.posCore_lastCut_changed_row_suitable_broken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.basic_truncate_of_posCovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.fact_truncate_append_of_posCovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.oscillates_basic_eventually_of_posNext_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.oscillates_suitable_of_posNext_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.single_high_nonSuitable_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_exists_posNext_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_single_high_nonSuitable_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_oscillates_suitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.limitLate_eq_at_S_of_nonSuitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_limitLate_eq_at_S_nonSuitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_limitLate_agrees_at_S_nonSuitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIBrokenSuitable.classI_single_high_nonSuitable_disagreement_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
