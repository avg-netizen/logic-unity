# Width-5 Compression and Unconditional ZFC Lower Bounds Beyond `coreBound`

- **Date:** 2026-12-22
- **Target:** `ROADMAP.md` Active 2, **RANK (W)** (Components 4, 6, 8) — width-5 compression and lower-bound laws beyond A-R2403 (`ε₁ ≤ narrowSup 5`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2323-gemini-rank-width-five.md`
- **Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveCompression.lean` (`LogicUnity.CrossRepo.GeminiRankWidthFiveCompression`)
- **Disjointness:** Strictly disjoint from `2026-12-22-2327-gemini-rank-width-threshold.md` (`n ≤ 4` / `NoSuitable` rank-zero collapse); no repository files edited.

## Summary of Results

Prior repo lower bounds for `narrowSup 5` (the supremum of ranks of valid, stable tapes of row width `≤ 5`) were:
- `ε₀ ≤ narrowSup 5` unconditionally (`RankWidthSeed.width_five_lower`, A-R2401) `[Lean]`;
- `ε₀ ^ ω ≤ narrowSup 5` conditional on `RankedFive` (`RankWidthPowers.powers_le`, A-R2402) `[Lean]`;
- `ε₁ ≤ narrowSup 5` conditional on `RankedTower` / `RankedFive` / `Bare.Available` (`RankWidthArrowBound.tower_bound`, `five_bound`, `available_bound`, A-R2403) `[Lean]`.

In `GeminiRankWidthFiveCompression.lean`, we prove **unconditionally in ZFC** (with no `RankedTower`, `RankedFive`, `Bare.Available`, or rank-existence hypothesis):

1. **General successor closure and limit-ordinal law for `narrowRanks n` (`n ≥ 5`)** `[lane]`:
   - `narrowRanks_succ_closed`: for every `n ≥ 5` and `α ∈ narrowRanks n`, inflating a witnessing tape by `Above.leaf = [nodeRow 0 3]` appends a row of length `5 ≤ n`, preserves `Valid`, `Stable`, and `Width n`, and gives `α + 1 ∈ narrowRanks n`.
   - `narrowRanks_lt_narrowSup` & `narrowRanks_add_omega_le`: for `n ≥ 5` and `α ∈ narrowRanks n`, `α < narrowSup n` and `α + ω ≤ narrowSup n`.
   - `narrowSup_isLimit`: for every `n ≥ 5`, `narrowSup n` is a limit ordinal (`Order.IsSuccLimit (narrowSup n)`).

2. **Direct width-5 calibration to `coreBound`** `[lane]`:
   - `named_pairs_width` & `bare_width`: every `Floor.bare n = base ++ Named.pairs 3 n` has `Width 5` (row lengths `3, 4, 5, 4`).
   - `bare_mem_narrowRanks` & `bo_series_eq_coreBound`: `BOCutSeries.partialSum BOCutSeries.gain n ∈ narrowRanks 5` for every `n`, and `⨆ n, partialSum gain n = coreBound` (combining `BOCutSeries.bo_exact_series` and `HeightWilkenTrace.rank_coreBound`).
   - **`coreBound_le_narrowSup_five`**: `coreBound ≤ narrowSup 5` unconditionally in ZFC.

3. **Strict breakthrough past `coreBound` and unbounded width expansion via `Stages.startTape k`** `[lane]`:
   - `startTape_width`: every native starter `Stages.startTape k = base ++ nodeRow 0 3 :: Stages.pairs 2 3 4 k` has `Width 5` (row lengths `3, 4, 5`, and `4` for every pair).
   - `startRank_mem_narrowRanks` & `startRank_mono`: using the unconditional `all_start_tapes_ranked k`, `startRank k ∈ narrowRanks 5` for every `k : ℕ`, and `startRank` is monotone in `k`.
   - `coreBound_le_startRank`: for every `k ≥ 2`, `coreBound ≤ startRank k` (via `Floor.bo_necessary`).
   - **`coreBound_lt_narrowSup_five`** & **`coreBound_add_omega_le_narrowSup_five`**: `coreBound < narrowSup 5` and `coreBound + ω ≤ narrowSup 5`, unconditionally in ZFC.
   - **`epsilon_one_lt_narrowSup_five`**: `ε₁ < coreBound < narrowSup 5` unconditionally in ZFC, strictly strengthening A-R2403 (`ε₁ ≤ narrowSup 5`) while removing all conditional hypotheses (`RankedTower`, `RankedFive`, `Bare.Available`).
   - **`startTape_unbounded_width_expansion`**: for every `k : ℕ`, `Stages.startTape k` is a valid, stable, unconditionally ranked width-5 tape whose `k`-step `M`-chain (`Stages.terminal k`) reaches a valid stable tape containing a row of length `2 * k + 5` and step `k + 2` with the exact same rank `startRank k`.

4. **6-point display, bare-width, and bare-start corollaries for `RoadRankB`** `[lane]`:
   - **`startRank_lt_six_display`**: for every image system `T : ImageSys O` and every 6-point display `v : Fin 6 → O`, `startRank k < v 0` for all `k : ℕ` (even though `Stages.startTape k` expands to width `2 * k + 5`).
   - **`coreBound_lt_six_display`**: `coreBound < v 0` for every 6-point display `v` of any image system `T`.
   - **`narrowSup_five_le_bare_width`**, **`coreBound_lt_bare_width_five`**, **`coreBound_lt_bare_start_six`**: for every `t : Bare.Available`, `coreBound < narrowSup 5 ≤ Bare.width t 5 ≤ Bare.start t 6`. (This tightens `coreBound` from below `Bare.start t 7` in `RoadRankBDecide` down to strictly below `Bare.width t 5` and `Bare.start t 6`.)

## Scope, Limitations, and Next Questions

- **What is proved vs. still open:** All bounds in Sections 1–3 are unconditional in ZFC; Section 4's `Bare.width t 5` and `Bare.start t 6` inequalities are stated cleanly for any `t : Bare.Available` (and the 6-point display bounds hold for any `Displays T v` without `Bare.Available`).
- **Exact size of `startRank k` and `narrowSup 5` vs. `narrowSup 6`:** We prove `coreBound + ω ≤ startRank 2 + ω ≤ narrowSup 5` and `nativeStartSup := ⨆ k, startRank k ≤ narrowSup 5`, but we do **not** yet calibrate `startRank k` (`k ≥ 2`) or `nativeStartSup` against `H`, `coreBound * ω`, or `narrowSup 6`, nor do we decide whether `narrowSup 5 = narrowSup 6` or `narrowSup 5 < narrowSup 6`. Those remain live RANK (W) questions `[conj]`.

## Lean Verification (`#print axioms`)

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveCompression.lean
```

Result: zero errors, zero warnings, no `sorry`, no `native_decide`. Verbatim `#print axioms` output:

```text
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowRanks_succ_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowRanks_add_omega_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowSup_isLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_le_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_add_omega_le_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.epsilon_one_lt_narrowSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startRank_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startTape_unbounded_width_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.startRank_lt_six_display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_six_display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.narrowSup_five_le_bare_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_bare_width_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveCompression.coreBound_lt_bare_start_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
