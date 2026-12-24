## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CLOSURE on I (`S = K`): `ReplyMatrix` Truth-Segment Cutoffs, Non-Core Ceilings, `Local`/`Reach` Separation, `GreatestCut` Partition, and `LastCut`/`posFailParam` Collapse

- **Date:** 2026-12-24 02:39 CST
- **Target:** `BLOCKED-OPUS56.md` item #4 — **CLOSURE on I** (`S = K`, components 3, 6, 9)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0221-gemini-closure-i-replymatrix-and-posfail.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIReplyMatrixBounds.lean` (module `LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds`, self-contained against the repository; no repository files edited)

## Honest Scope & Status

**`CLOSURE on I` (`S = K`) remains OPEN.** This deliverable does **not** prove `S = K`, does **not** rule out `InteriorObstruction` (`ReplyMatrix`), and does **not** rule out `LastObstruction` (`LastCut` / `EdgeArrays`). All 19 public theorems below are unconditional ZFC structural theorems (no large cardinals, no extra hypotheses) sharpening both obstruction branches.

No numerical values below $\varepsilon_0$ appear in this memo, so no `R1Calculator` checks apply.

## Graded Results Summary

All 19 public theorems below are **Lean-checked** (compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIReplyMatrixBounds.lean`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, axioms restricted to `[propext, Classical.choice, Quot.sound]`).

Let `O := botI reg`, `D := leastPosCoreI reg`, `S := stageOneI reg`, `K := leastCoreI reg`, `stageJump reg := min {z | S ≤ posNext z}`, and (when `¬PosCoreI S`) `posFailParam reg hnp := min {p | ¬PosCovers p S}`.

### 1. General `Reach` vs `PosCovers`, `PosCoreI`, and `stageJump` (**Lean-checked**)

- `posCoreI_of_posCovers_reach`: `PosCovers r b → Reach r b → PosCoreI r` (weakens `positive_core_of_cover_reach` from signed `Covers` to positive `PosCovers`).
- `posCoreI_of_reach_stageOneI`: Under `PosCoreI S`, any `r < S` with `Reach r S` satisfies `PosCoreI r ∧ r < stageJump reg`.
- `not_reach_stageOneI_of_stageJump_le`: Under `PosCoreI S`, every `z ∈ [stageJump reg, S)` satisfies `¬Reach z S ∧ Safe z S`.
- `not_reach_stageOneI_of_stageJump_le_lt_posFailParam`: In Class III (`¬PosCoreI S`), every `z ∈ [stageJump reg, posFailParam reg hnp)` satisfies `¬Reach z S`.

### 2. `GreatestCut` Partition & `LastCut`/`EdgeArrays`/`posFailParam` Collapse (**Lean-checked**)

- `cutLimit_le_greatestCut`: Under `CutLimit S`, the unique `GreatestCut g` satisfies `S ≤ g`.
- `greatestCut_lt_stageOneI_summary`: If `GreatestCut g` and `g < S`, then `LastCut g S ∧ g < stageJump reg ∧ ¬CutLimit S ∧ ¬InteriorObstruction reg`.
- `lastCut_le_greatestCut`: Any `LastCut a S` satisfies `a ≤ g`, with `a = g` whenever `g < S`.
- `edgeArrays_limit_dichotomy_of_posCoreI`: Under `LastCut a S` and `PosCoreI S`, the limit `r` from `EdgeArrays reg a` (`a < r ≤ S`, `Reach r S`, `∀ x, ¬x ⋖ r`) satisfies either `(r < stageJump reg ∧ PosCoreI r ∧ ¬Cut r)` or `r = S` (in particular, `r` cannot lie in `[stageJump reg, S)`).
- `lastCut_stepUp_posJump_collapse`: If `LastCut a S` and `S < posNext (stepUp reg a)`, then `¬PosCoreI S` (Class III), `S < K`, and all three distinguished parameters collapse to `stepUp reg a`:
  `stageJump reg = stepUp reg a ∧ leastFailParamI reg hSK = stepUp reg a ∧ posFailParam reg hnp = stepUp reg a`.
- `classIII_leastFailParam_dichotomy`: In Class III (`¬PosCoreI S`), `S < K` holds and either:
  1. `leastFailParamI reg hSK = posFailParam reg hnp` (positive failure: `¬PosCovers` and `S < posNext`), or
  2. `leastFailParamI reg hSK < posFailParam reg hnp` (purely negative failure: `PosCovers` and `posNext ≤ S`, yet `¬Covers`).

### 3. Exact `ReplyMatrix` Truth-Segment Cutoffs & `Local`/`Reach` Separation (**Lean-checked**)

For any `m : ReplyMatrix reg S p xs l x q b Y B`:

- `replyMatrix_endpoint_absent_above`: `∀ y, q ≤ y → ¬Fact (extendPair xs l x b ++ [y]) (l + 1)` (the limit reply `b` fails at every `y ≥ q`, including every `Y n` and `S`).
- `replyMatrix_true_below_roof`: `∀ i y, q ≤ y → y ≤ Y i → Fact (extendPair xs l x (B i) ++ [y]) (l + 1)`.
- `replyMatrix_false_above_next_roof`: `∀ i y, Y (i + 1) ≤ y → ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)` (in particular at `y = S`).
- `replyMatrix_reply_at_q`: `∀ i, Reply q xs l [x] [B i]` (every `B i` is already a valid reply at the base cut `q`).
- `replyCutoff_spec` & `replyCutoff_strictMono`: Defining `replyCutoff reg m i := min {y | q ≤ y ∧ ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)}`, we have `Y i < replyCutoff reg m i ≤ Y (i + 1)`, `StrictMono (replyCutoff reg m)`, and for all `y ≥ q`:
  `Fact (extendPair xs l x (B i) ++ [y]) (l + 1) ↔ y < replyCutoff reg m i`.
- `replyMatrix_not_local_and_not_reach_q`: For all `i < j`:
  `¬Local q (Y i) (replyCutoff reg m i)`, `¬Local q (Y i) (Y j)`, and for every `z ∈ [q, Y i]`, `¬Reach z (replyCutoff reg m i) ∧ ¬Reach z (Y j) ∧ Safe z (Y j)`.

### 4. Non-Core `ReplyMatrix` Ceiling Bounds & Strengthened `posNext p`-Local Separation (**Lean-checked**)

For any `m : ReplyMatrix reg S p xs l x q b Y B` with `¬PosCoreI p`:

- `replyMatrix_noncore_ceiling`:
  - `(∀ z ∈ xs, z < posNext p) ∧ x < posNext p ∧ (∀ n, B n < posNext p) ∧ b ≤ posNext p`;
  - `posNext (posNext p) = S ∧ stageJump reg ≤ posNext p`;
  - either `(stageJump reg ≤ p ∧ posNext p = S)` or `(p < stageJump reg ∧ stageJump reg ≤ posNext p ∧ posNext p < S)`.
- `replyMatrix_noncore_not_local_posNext`: Whenever `i < j` and `posNext p ≤ Y i`:
  - `¬Local (posNext p) (Y i) (replyCutoff reg m i)` and `¬Local (posNext p) (Y i) (Y j)`;
  - for every `z ∈ [posNext p, Y i]` (strictly extending below `q` whenever `posNext p < q`), `¬Reach z (Y j) ∧ Safe z (Y j)`.

## Remaining Open Questions

1. **Ruling out `InteriorObstruction` (`ReplyMatrix`):** Does `ReplyMatrix` survive at a positive core `p < stageJump reg` or a top non-core `p` with `posNext (posNext p) = S` and `b ≤ posNext p`? In particular, when `¬PosCoreI p` and `b < posNext p`, can `b` be reflected or promoted against the strictly increasing `replyCutoff reg m` sequence?
2. **Ruling out `LastObstruction` (`LastCut` / `EdgeArrays`):** Even under `PosCoreI S`, ruling out a purely negative failure `p* > a` (`PosCovers p* S`, `¬Covers p* S`) or an `EdgeArrays` limit `r ∈ (a, stageJump reg)` with `PosCoreI r ∧ ¬Cut r` (or `r = S`) remains open.

## Verification & Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIReplyMatrixBounds.lean
```

Verbatim output (exit code 0):
```text
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.posCoreI_of_posCovers_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.posCoreI_of_reach_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.not_reach_stageOneI_of_stageJump_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.not_reach_stageOneI_of_stageJump_le_lt_posFailParam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.cutLimit_le_greatestCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.greatestCut_lt_stageOneI_summary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.lastCut_le_greatestCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.edgeArrays_limit_dichotomy_of_posCoreI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.lastCut_stepUp_posJump_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.classIII_leastFailParam_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_endpoint_absent_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_true_below_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_false_above_next_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_reply_at_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyCutoff_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyCutoff_strictMono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_not_local_and_not_reach_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_noncore_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds.replyMatrix_noncore_not_local_posNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
