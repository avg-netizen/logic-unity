## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CROSS-ROOT: Unconditional Resolution of `RoadCrossRoot.Open.FourRanked`

- **Date:** 2026-12-24
- **Target:** `RoadCrossRoot.Open.FourRanked` (`BLOCKED-OPUS56.md` Row 1, `ROADMAP.md` Queue → `CROSS-ROOT`, `LogicUnity/CrossRepo/RoadCrossRootMainOpen.lean` §3)
- **Status:** **RESOLVED (unconditionally in ZFC, Lean-checked)**
- **Lean file:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFourRanked.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootFourRanked`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0238-gemini-cross-root-four-ranked.md`

---

## 1. Executive Summary

`RoadCrossRoot.Open.FourRanked` asks whether all four valid 4-row tapes outside `Wide.OrdA` — the list `Count.out4` defined in `RoadCrossRootOpsCountFour.lean` — have raw Qi ranks (`Ranked P := ∃ α, HasRankRaw P α`), without assuming a normal measure / large cardinal hypothesis (`allRanked_measure`).

We prove **[Lean-checked]**:

1. **`fourRanked : RoadCrossRoot.Open.FourRanked`** holds unconditionally in ZFC.
2. **Exact rank `0` for all four tapes (`out4_rank_zero`):** Every `P ∈ Count.out4` satisfies `HasRankRaw P 0`, even though all four fall under Rule 4 (`Raw.case P = .limit`) and lie outside `Wide.OrdA` (and hence outside `OrdC`, `OrdK`, `OrdP`, `OrdZ`, `OrdW`).
3. **General exact-rank upgrade of `RawShortRanked`:**
   - `short_patterns_rank_zero`: Every valid pattern whose rows all have length `≤ 4` has exact raw rank `0` (`HasRankRaw P 0`).
   - `short_prefix_rank_zero_of_ne_succ` and `short_prefix_rank_one_of_succ`: Every valid pattern whose rows below the last row have length `≤ 4` has exact raw rank `1` if `Raw.case P = .successor`, and exact raw rank `0` otherwise (including `.limit` cases, where every `E P (m + 1)` lands in the `≤ 4`-length class and therefore has rank `0`, giving `⨆ m, 0 = 0`).
4. **Consequences (`out4_rank_zero_outside_OrdA`, `out4_not_eps0`, `leastEps0_iff_excluding_out4`, `out4_askB_halts`, `out4_askF_halts`):**
   - `Wide.OrdA` misses even rank-0 valid 4-row tapes.
   - None of the four tapes in `Count.out4` can have rank `ε₀`, removing `Count.out4` from the `LeastEps0` obligation.
   - Both `askB Wide.leafA` (returning `some false`) and `askF` halt on all four tapes in `Count.out4`.

---

## 2. Explicit Description of the Four Tapes in `Count.out4`

In `RoadCrossRootOpsCountFour.lean`, `Count.out4` consists of `base ++ suffix` where `base = [([0, 1, 2], 1), ([0, 1, 2, 3], 1)]` and `suffix` ranges over:

1. `[([1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]`
2. `[([0, 1, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]` (previously `RawShortRanked.control_5`)
3. `[([2, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]` (previously `RawShortRanked.control_2`)
4. `[([1, 2, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]`

All four tapes satisfy **[Lean-checked]**:
- `∀ r ∈ P.dropLast, r.1.length ≤ 4` (`out4_dropLast_short`, since rows 1–3 have lengths `3, 4, 3` or `3, 4, 4`),
- `Raw.case P = .limit` (`out4_case_limit`),
- `HasRankRaw P 0` (`out4_rank_zero`),
- `Valid P ∧ P.length = 4 ∧ HasRankRaw P 0 ∧ ¬ Wide.OrdA P` (`out4_rank_zero_outside_OrdA`).

---

## 3. Proof Structure and Scope Notes

### Proof mechanism **[Lean-checked]**
- `RawShortRanked.short_patterns_ranked` (derived from `AstraA7.thin_ranked`) establishes `Ranked P` whenever `Valid P` and `∀ r ∈ P, r.1.length ≤ 4`.
- In `hasRankRaw_eq_zero_of_short`, we induct on `hr : HasRankRaw P α`:
  - `.zero` gives `α = 0`.
  - `.successor` requires a last row of length `5` (`last_row_length_of_succ`), and `.limit` requires a last row of length `6` (`last_row_length_of_limit`), both impossible when every row has length `≤ 4`.
  - `.del` drops the last row, preserving `Valid` and row length `≤ 4`.
  - `.trans` (`M`) preserves `Valid` and row length `≤ 4` via `RawShortRanked.call_rows`.
  - Hence `α = 0`, yielding `short_patterns_rank_zero`.
- For one arbitrary row on top of a `≤ 4`-length prefix (`short_prefix_rank_zero_of_ne_succ` and `short_prefix_rank_one_of_succ`), `RawShortRanked.short_prefix_ranked` gives `∃ α, HasRankRaw P α`, and case analysis on `HasRankRaw` reduces every child call to `hasRankRaw_eq_zero_of_short` via `RawShortRanked.call_rows`:
  - `.zero`, `.del`, `.trans` yield `0`.
  - `.limit` yields `⨆ m : ℕ, (0 : Ordinal.{0}) = 0`.
  - `.successor` yields `0 + 1 = 1`.
- Applying `short_prefix_rank_zero_of_ne_succ` to `Count.out4` gives `out4_rank_zero` and `fourRanked`.

### Plain statement of scope & prior repo work
- `RawShortRanked.short_prefix_ranked` already existed in the repository and already gave `Ranked` for two of the four `Count.out4` tapes (`control_2` and `control_5`) as standalone examples. The proof of `FourRanked` itself is therefore a short connection from `RawShortRanked.short_prefix_ranked` to `Count.out4`; the mathematical strengthening added here is the exact rank determination (`HasRankRaw P 0` for all `≤ 4`-row valid patterns and all four `Count.out4` tapes, and `0`/`1` dichotomy for one-row extensions), together with the formal closure of `RoadCrossRoot.Open.FourRanked` and its corollaries.
- This resolves `FourRanked`, **not** `FourExact` (which concerns `Count.long4 ++ Count.open4 ⊆ Wide.OrdA`) and **not** `LeastEps0` in full (which still requires ruling out rank `ε₀` for `OrdZ` and `Count.long4 ++ Count.open4` at length `≤ 4`).
- No numerical values below `ε₀` beyond the exact ordinals `0` and `1` appear, so `R1Calculator` checks are not needed.

---

## 4. Lean Verification & `#print axioms` Output

Compiled cleanly against the unmodified repository using:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootFourRanked.lean
```
Exit status: `0` (zero errors, zero warnings, no `sorry`, no `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_patterns_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_zero_of_ne_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_one_of_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.fourRanked' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_not_eps0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.leastEps0_iff_excluding_out4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_askB_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_askF_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
