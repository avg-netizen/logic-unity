## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Width-5 Bank Continuation with Unbounded Repeated Wide Cells

- **Date:** 2026-12-24
- **Target:** Sub-item of Row #3 of `BLOCKED-OPUS56.md` (`RANK (W)`, fixed row width; `ROADMAP.md` Active Target 1, components 4, 6, 8) — lowering `DotRankWidthCompressionContinuation.repeated_wide` unconditionally from row-width `6` to row-width `5`.
- **Lean Deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveContinuation.lean` (module `LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation`)
- **Claim File:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0205-gemini-rank-width-five-continuation.md`

---

## 1. Summary & Claim Grades

`2026-12-23-2023-gemini-rank-width-five-bank-parity.md` lowered the four width-6 spike theorems in `DotRankWidthCompressionBank` (`unbounded_one_move`, `unbounded_live`, `necessary_spike`, `actual_bank_replay`) to width `5`, while explicitly leaving `DotRankWidthCompressionContinuation.repeated_wide` at width `6` because `DotRankWidthCompressionContinuationCore.before` embeds the length-6 limit row `nodeRow (b n D) (b n D + 1)`.

We resolve that open sub-item unconditionally at width `5`:

1. **Width-5 continuation theorem (`repeated_wide_five`) — Lean-checked.**
   For every `n m : ℕ` and every width-5 bank `K : Bank n D` (`N : Bounded 5 D`), there is a valid, strictly `Stable`, width-5 tape `start5 n D` that reaches a native `.limit` tape `child5 n D` in four raw `M` moves:
   $$\text{start5 } n\ D \xrightarrow{M} \text{stage1 } n\ D \xrightarrow{M} \text{stage2 } n\ D \xrightarrow{M} \text{stage3 } n\ D \xrightarrow{M} \text{child5 } n\ D,$$
   such that `case (child5 n D) = .limit` and the single dyadic `E` expansion `E (child5 n D) m` succeeds and contains at least $2^m$ rows of width $7 + 2n$ (`> 6 + 2 * n`).

2. **Standalone unconditional width-5 corollary (`repeated_wide_five_uncond`) — Lean-checked.**
   Instantiating `D = []` yields, for every `n m : ℕ`, a concrete valid, strictly `Stable`, width-5 tape reaching a `.limit` tape in four raw `M` steps whose `m`-th `E` expansion retains at least $2^m$ rows of width `> 6 + 2 * n`.

3. **Exact translation property of `r7 y` (`apEntry_r7`, `ap_r7`) and stability of translated suffix (`stage3_stable_aux`) — Lean-checked.**
   For `y ≥ 13`, the length-7 row `r7 y = ([0, 1, 2, y, y+1, y+2, y+3], 3)` acts as the exact translation `v ↦ v + y` on every entry `v ≤ y`, and copying rows `2 .. y - 1` of the stable prefix `pre2 n D` via `r7 y` produces a strictly `Stable` tape `stage3 n D` without triggering any further completion.

---

## 2. Construction Overview

Let `x := b n D = 5 + n + D.length ≥ 5` and `y := x + n + 8 ≥ 13`. Define:
- `launch j := ([2, j, j+1, j+2, j+3], 2)` (length 5),
- `drive5 x := ([4, x, x+4, x+5, x+6], 2)` (length 5),
- `before5 n D := ready n D ++ [bridge x, nodeRow 0 (x+1), nodeRow 0 (x+2), launch (x+1), rail (4+n) (x+4)]` (all rows length `≤ 5`),
- `start5 n D := before5 n D ++ [drive5 x]` (`Valid`, `Stable`, `Bounded 5`).

The four raw `M` moves execute as follows:

1. **`start5 n D → stage1 n D` (`step1_tag`, `step1_move`):**
   `drive5 x` copies the 4-row span `[bridge x, nodeRow 0 (x+1), nodeRow 0 (x+2), launch (x+1)]` to `[wake5 x, nodeRow 0 (x+6), nodeRow 0 (x+7), launch (x+6)]`. The three trailing rows have trivial completion; `wake5 x` completes with `req5 = (List.range' 4 (n+1)).reverse` into the `(n+2)`-row block `block5 n D` ending in `wideCell5 n D` of length `7 + 2 * n`, shifting the three trailing rows to `[nodeRow 0 (y-1), nodeRow 0 y, launch (y-1)]`.
2. **`stage1 n D → stage2 n D` (`step2_tag`, `step2_move`):**
   `launch (y-1)` copies `nodeRow 0 (y-1)` to `([0, 1, y, y+1, y+2], 2)`, whose completion inserts `[2]` and produces `[nodeRow y (y+1), r7 y]` (generalizing the `RankWidthSeed` mechanism to arbitrary height `y`).
3. **`stage2 n D → stage3 n D` (`step3_tag`, `step3_move`):**
   `r7 y` copies rows `2 .. y-1` of `pre2 n D` via the exact translation `(· + y)`. Since `block5 n D` already lies inside rows `2 .. y-2`, its translated copy `B0 n D` retains `mapRow (· + y) (wideCell5 n D)` of length `7 + 2 * n`, and the last copied row `nodeRow 0 (y-1)` maps to `copyNode y = ([y, y+1, y+2, 2*y-1, 2*y], 2)`. Because every suitable row in a valid tape satisfies `2 ≤ gapHi`, the translated suffix is already `Stable` (`stage3_stable_aux`), so `finish` is a no-op.
4. **`stage3 n D → child5 n D` (`step4_tag`, `step4_move`):**
   `copyNode y` copies `nodeRow y (y+1)` to the terminal even-length limit row `nodeRow (y+2) (2*y-1)` immediately after `B0 n D`. `child5 n D = pre3 n D ++ B0 n D ++ [nodeRow (y+2) (2*y-1)]` satisfies `case (child5 n D) = .limit` and `(pre3 n D).length + 1 = y + 2`, so `E_suffix` applies directly (`child5_E`), giving `2^m ≤ countWide (6 + 2 * n) Q`.

---

## 3. Scope & Limitations (Plain Statement)

- **Multi-step vs. single-step:** Unlike the width-6 theorem `DotRankWidthCompressionContinuation.repeated_wide` (which reaches a `.limit` child in 1 `M` step by embedding the length-6 row `nodeRow (b n D) (b n D + 1)` in the input), the width-5 theorem requires **4 raw `M` steps** (`start5 → stage1 → stage2 → stage3 → child5`). This is structurally unavoidable if the starting tape is `Bounded 5`, because no width-5 row can be a limit row (`nodeRow q j` for `q ≠ 0` has length 6), and `copied` preserves `Bounded 5`, so at least one `M`-completion is required just to synthesize a limit row and another to place a copied bank under a limit continuation.
- **Full `RANK (W)` remains open:** This result rules out any naive attempt to bound width-5 raw runs by claiming that wide cells generated from width-5 inputs cannot be repeated unboundedly under a native `.limit` continuation. It does **not** settle whether `narrowSup 5 = Ω` or `narrowSup 5 < Ω`.

---

## 4. Verification & `#print axioms`

Compiled cleanly with zero errors and zero warnings via:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveContinuation.lean
```

Verbatim `#print axioms` output (`EXIT=0`):
```text
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_width' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step1_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step2_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step3_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step4_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.child5_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.child5_E' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.repeated_wide_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.repeated_wide_five_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
