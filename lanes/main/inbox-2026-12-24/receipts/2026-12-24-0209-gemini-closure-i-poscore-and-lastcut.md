## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CLOSURE on I (`S = K`): `PosCoreI S` Equivalence, Class III `posFailParam` Anatomy, `LastCut` Jump Bounds, and Unconditional Non-Core `ClosedHead` / `ReplyMatrix` Head Pinning

- **Date:** 2026-12-24 02:16 CST
- **Target:** `BLOCKED-OPUS56.md` item #4 — **CLOSURE on I** (`S = K`, components 3, 6, 9)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0209-gemini-closure-i-poscore-and-lastcut.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosCoreLastCut.lean` (module `LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut`, self-contained against the repository; no repository files edited)

## Honest Scope & Status

**`CLOSURE on I` (`S = K`) remains OPEN.** This deliverable does **not** prove `S = K`, `PosCoreI S`, or `CutLimit S`. Every result below is an unconditional ZFC structural theorem (no large cardinals, no extra hypotheses) that sharpens the anatomy of all three positive-stage obstruction classes (`Class I`, `Class II`, `Class III`) and reduces `S = K` under `CutLimit S` to a narrower set of active heads.

No numerical values below $\varepsilon_0$ are used in this memo, so no `R1Calculator` checks apply.

## Graded Results Summary

All 20 public theorems below are **Lean-checked** (compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosCoreLastCut.lean`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, axioms restricted to `[propext, Classical.choice, Quot.sound]`).

### 1. Exact `PosCoreI S` Equivalence & Limit Continuity of `PosCovers` (**Lean-checked**)

Let `O := botI reg`, `D := leastPosCoreI reg`, `S := stageOneI reg`, `K := leastCoreI reg`, and `stageJump reg := min {z | S ≤ posNext z}`.

- `posCovers_of_forall_lt_posCovers`: If `z` has a predecessor below it (`∃ y, y < z`), is a limit (`∀ x < z, ∃ y, x < y ∧ y < z`), and satisfies `∀ y < z, PosCovers y d`, then `PosCovers z d`.
- `posCoreI_stageOneI_iff_forall_posCovers`: `PosCoreI S ↔ ∀ z < S, PosCovers z S`.
- `posCoreI_stageOneI_iff_forall_posNext_le`: `PosCoreI S ↔ ∀ z < S, posNext z ≤ S`.
- `not_posCoreI_stageOneI_iff`: `¬PosCoreI S ↔ ∃ z < S, S < posNext z`.
- `posNext_stageJump_eq_of_posCoreI`: `PosCoreI S → posNext (stageJump reg) = S`. *(Note: the converse is **not** automatic — in Class III, `posNext (stageJump reg) = S` can still hold while some `z ∈ (stageJump reg, S)` jumps strictly above `S`, which is why the predecessor dichotomy in §2 has two branches.)*

### 2. Class III Anatomy (`¬PosCoreI S`): Least Positive Failing Parameter `posFailParam` (**Lean-checked**)

When `¬PosCoreI S`, define `posFailParam reg hnp := min {p | ¬PosCovers p S}`.

- `posCovers_stageOneI_iff_lt_posFailParam`: `PosCovers q S ↔ q < posFailParam reg hnp` (exact initial-segment characterization), with `D < posFailParam reg hnp < S`, `stageJump reg ≤ posFailParam reg hnp`, and `S < posNext (posFailParam reg hnp)`.
- `exists_covBy_posFailParam`: `posFailParam reg hnp` is **always a successor** (`∃ b, b ⋖ posFailParam reg hnp`) with `PosCovers b S`, `posNext b ≤ S`, and `S < posNext (posFailParam reg hnp)`.
- `posFailParam_witness_mem_pred_and_high`: For `b ⋖ posFailParam reg hnp`, every finite set `F : Finset Ω` witnessing `¬PosCovers (posFailParam reg hnp) S` must contain `b` (`b ∈ F`) and at least one element `x ∈ F` with `S ≤ x`.
- `classIII_lastCut_and_failParam_order`: In Class III, `S < K` and `LastCut a S` holds with the exact ordering
  `D ≤ a < leastFailParamI reg hSK ≤ posFailParam reg hnp < S`.
- `posFailParam_pred_stageJump_dichotomy`: For `b ⋖ posFailParam reg hnp`, either:
  1. `b < stageJump reg`, `stageJump reg = posFailParam reg hnp`, and `posNext b < S < posNext (posFailParam reg hnp)`, **or**
  2. `stageJump reg ≤ b`, `posNext b = S < posNext (posFailParam reg hnp)`, and `¬PosCoreI b`.
- `not_posCoreI_greatestCut_ne_stageOneI`: For the unique `GreatestCut g`, `¬PosCoreI S` forces `g ≠ S` — either `g < S ∧ LastCut g S` or `S < g`.

### 3. `Covers` vs `posNext`, `LastCut` Jump Bounds, and Class I Purely Negative Failure (**Lean-checked**)

- `posNext_le_of_covers_stageOneI`: `b < S → Covers b S → posNext b ≤ S`.
- `posNext_eq_of_stageJump_le_covers`: `stageJump reg ≤ b → b < S → Covers b S → posNext b = S`.
- `lastCut_lt_stageJump`: If `LastCut a S`, then `a < stageJump reg`, and every cut `c < S` satisfies `c ≤ a < stageJump reg` and `posNext c ≤ a < S`.
- `classI_leastFailParam_purely_negative`: In Class I (`stageJump reg = S`), if `S < K`, then:
  1. `PosCoreI S` holds and `¬CutLimit S`, so `∃ a, LastCut a S ∧ a < leastFailParamI reg hSK`;
  2. the least failing parameter `p* = leastFailParamI reg hSK` is a **purely negative failure**: `¬Covers p* S`, yet `PosCovers p* S`, `posNext p* < S`, and `posNext (posNext p*) < S`.

### 4. Unconditional Non-Core `ClosedHead`, `EscapeAt`/`ReplyMatrix` Head Pinning, and Exact `S = D` Reduction (**Lean-checked**)

- `closedHead_of_noncore_posNext_two_lt`: For any `p, d` with `(Set.Iio p).Countable`, `¬PosCoreI p`, and `posNext (posNext p) < d`, **`ClosedHead d p` holds unconditionally** (handling short rows `xs.length < l + 1` via `fact_iff_shape_of_len_lt` + `Recurs.shape` and long rows `l + 1 ≤ xs.length` via `noncore_terminal_stable` + `Recurs.above`).
- `not_escapeAt_of_noncore_posNext_two_lt`: Consequently, whenever `PosCoreI d` and `p < d`, `¬PosCoreI p ∧ posNext (posNext p) < d → ¬EscapeAt d p`.
- `escapeAt_head_dichotomy`: Under `CutLimit S`, every escaping head `p < S` (`EscapeAt S p`) falls into one of two disjoint regimes:
  1. `PosCoreI p ∧ p < stageJump reg`, **or**
  2. `¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p`, with `c < posNext p` for every positive core `c < S` and `c < p` for every positive-core cut `c < S`.
- `replyMatrix_roofs_posNext_eq`: Every roof `Y n` of a `ReplyMatrix` at `S` satisfies `stageJump reg < Y n ∧ Y n < S ∧ Cut (Y n) ∧ posNext (Y n) = S ∧ ¬PosCoreI (Y n)`.
- `replyMatrix_head_dichotomy`: The head `p` of any `ReplyMatrix` at `S` obeys the exact same head dichotomy as `EscapeAt S p`.
- `cutLimit_stageOneI_eq_leastCoreI_iff_active_heads`: Under `CutLimit S`,
  `S = K ↔ (∀ p < stageJump reg, PosCoreI p → ¬EscapeAt S p) ∧ (∀ p < S, ¬PosCoreI p → posNext (posNext p) = S → ¬EscapeAt S p)`.
- `cutLimit_eq_leastPosCoreI_iff`: When `CutLimit S` and `S = D` (no positive cores below `S`), every escaping head `p < S` unconditionally has `posNext (posNext p) = S ∧ stageJump reg ≤ posNext p`, and
  `S = K ↔ ∀ p < S, posNext (posNext p) = S → ¬EscapeAt S p`.

## Remaining Open Bottlenecks (Conjectural / Open Targets)

1. **Ruling out `LastObstruction` (`LastCut a S`):** Even in Class I (`stageJump reg = S`, `PosCoreI S`), `LastCut a S` with a purely negative failure `p* > a` (`PosCovers p* S`, `posNext (posNext p*) < S`, `¬Covers p* S`) is not yet ruled out. Ruling out Class III (`¬PosCoreI S`) reduces to ruling out a successor `posFailParam` (`b ⋖ posFailParam < S`) whose every `¬PosCovers` witness contains `b` and a point `≥ S`.
2. **Ruling out `InteriorObstruction` under `CutLimit S`:** Now reduced strictly to ruling out `EscapeAt S p` (equivalently `ReplyMatrix` at `S`) at either (a) a positive core `p < stageJump reg` (necessarily `≥` every positive-core cut `< S`), or (b) a top non-core head `p` with `posNext (posNext p) = S` (the sole case when `S = D`).

## Verification & Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIPosCoreLastCut.lean
```

Verbatim output (exit code 0):
```text
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posCovers_of_forall_lt_posCovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posCoreI_stageOneI_iff_forall_posCovers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posCoreI_stageOneI_iff_forall_posNext_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.not_posCoreI_stageOneI_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.exists_covBy_posFailParam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posFailParam_witness_mem_pred_and_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.classIII_lastCut_and_failParam_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posFailParam_pred_stageJump_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.not_posCoreI_greatestCut_ne_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posNext_le_of_covers_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.posNext_eq_of_stageJump_le_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.lastCut_lt_stageJump' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.classI_leastFailParam_purely_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.closedHead_of_noncore_posNext_two_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.not_escapeAt_of_noncore_posNext_two_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.escapeAt_head_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.replyMatrix_roofs_posNext_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.replyMatrix_head_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.cutLimit_stageOneI_eq_leastCoreI_iff_active_heads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut.cutLimit_eq_leastPosCoreI_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
