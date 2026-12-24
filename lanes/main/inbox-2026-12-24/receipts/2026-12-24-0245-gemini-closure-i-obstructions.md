## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# CLOSURE on I (`S = K`): `stageJump` Cofinality Closure, `ReplyMatrix` Head-to-Limit Reach & `replyCutoff` Cut/`TestLoss` Dichotomy, and `LastCut`/`EdgeArrays` Structure

- **Date:** 2026-12-24
- **Target:** `BLOCKED-OPUS56.md` item #4 (`CLOSURE on I`, `S = K`, components 3, 6, 9)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0245-gemini-closure-i-obstructions.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIObstructions.lean` (module `LogicUnity.CrossRepo.GeminiClosureIObstructions`, compiled cleanly against the repo as it is with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`)
- **Numerical values below $\varepsilon_0$ / Wilken printed values:** None appear in this work (pure ZFC crossing-theory / `Reg Ω` analysis).

---

## 1. Honest Scope & Status

**`CLOSURE on I` (`S = K`) remains open.** This deliverable does **not** unconditionally eliminate either `InteriorObstruction reg` or `LastObstruction reg` in `signed_gap_exact : S < K ↔ InteriorObstruction reg ∨ LastObstruction reg`.

What is proved here (all 20 theorems **Lean-checked**, self-contained against the repository with no inbox imports) is a tighter set of structural reductions on both branches:

1. **Unconditional `stageJump` / cofinal-`PosCoreI` closure under `CutLimit S`:** If `CutLimit S` holds and `stageJump reg = S` (in particular, if `PosCoreI` is cofinal below `S`), then **`S = K` unconditionally** — `InteriorObstruction reg` is ruled out completely. More generally, `stageJump reg = S` forces `PosCoreI S`, kills `InteriorObstruction reg`, and reduces `S < K ↔ LastObstruction reg`.
2. **`ReplyMatrix` head-to-endpoint reach & cut-free band:** In any `ReplyMatrix reg S p xs l x q b Y B`, the head `p` reaches every reply `B n` and the endpoint `b` (`Reach p (B n)`, `Reach p b`), there is **no `Cut` strictly between `p` and `b`**, any `PosCoreI` in `(p, b]` forces `PosCoreI p`, and `stageJump reg ≤ q` with `[q, S)` completely free of `PosCoreI` (every `z ∈ [q, S)` has `¬PosCoreI z` and `posNext z = S`).
3. **Exact `Cut` & successor/limit `TestLoss` dichotomy at every `replyCutoff reg m i`:** For every `i : ℕ`, the least ordinal `c = replyCutoff reg m i ∈ (Y i, B i]` where `¬Local q (Y i) c` is unconditionally a **`Cut`** (hence `First c`, `¬PosCoreI c`, `posNext c = S`), fails `Local q z c` and `Reach z c` from every `z ∈ [q, c)`, has `TestLoss reg q S t` in every `[z, c)` for `q < z < c`, and satisfies an exact dichotomy: either `c` is a successor of a `TestLoss reg q S` point `z ⋖ c`, or `c` is a limit ordinal carrying `LossCuts reg q c`, `CutLimit c`, and `¬CofinalSignedCopy reg c`.
4. **`LastCut` threading/separation, `EdgeArrays` cofinal positive cores, and Class III global partition:** Every `LastCut a S` is threaded to every `b ∈ [a, S)` (giving `Reach a b` and `Separates a (Set.Iic b)`), and if `¬Cut S` then also at `S` itself (`Threaded a S`, `Reach a S`, `Separates a (Set.Iic S)`). Under `LastCut a S` and an `EdgeColumn` family cofinal in `r < S` with `∀ u < r, PosCovers u S`, `r` is a limit of non-cut positive cores strictly below `stageJump reg`. Finally, in Class III (`¬PosCoreI S`), `¬CutLimit S`, `¬InteriorObstruction reg`, `LastObstruction reg`, `∃ a, LastCut a S`, `∀ g, GreatestCut g → g ≠ S`, and `stageJump reg ≤ posFailParam reg hnp < S` all hold simultaneously.

**Why these results are weaker than `S = K`:**
- In Section 1, `stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq` requires both `CutLimit S` and `stageJump reg = S` (equivalently, ruling out an upper cut `q < S` above which no `PosCoreI` exists). Whether `CutLimit S` alone forces `stageJump reg = S` (i.e., whether `InteriorObstruction reg` is impossible) remains open.
- In Section 3, the `replyCutoff` dichotomy shows each row of a `ReplyMatrix` hits a `Cut` with `TestLoss` cofinal below it (or immediately below it), pinning down the fine structure of `InteriorObstruction`, but does not yet derive a contradiction from `ReplyMatrix`.
- In Section 4, `edgeArrays_cofinal_posCoreI_of_lt` requires `r < S` and `∀ u < r, PosCovers u S`, and `lastCut_threaded_and_separates` gives full threading up to `S` under `¬Cut S`, but ruling out `LastObstruction reg` (including Class III `¬PosCoreI S`) remains open.

---

## 2. Detailed Summary of Results (All Graded)

### Section 1: `stageJump` & `PosCoreI` Cofinality Closure

Here `stageJump reg` is defined cleanly in-file as the least ordinal `≤ S` above which no `PosCoreI` below `S` exists (`∀ z, stageJump reg ≤ z → z < S → ¬PosCoreI z`, and every `PosCoreI c` with `c < S` satisfies `c < stageJump reg`), matching `stageJump` in `GeminiClosureIReplyMatrixBounds.lean` without importing any inbox file.

| Theorem | Statement (informal) | Grade |
|---|---|---|
| `stageJump_eq_stageOneI_of_cofinal_posCoreI` | If `PosCoreI` is cofinal below `S`, then `stageJump reg = S`. | **Lean-checked** |
| `posCoreI_of_stageJump_eq_stageOneI` | `stageJump reg = S → PosCoreI S` (via `posFailParam_lt_stageOneI` and `stageJump ≤ posFailParam`). | **Lean-checked** |
| `escapeAt_stageJump_le_cut` | If `EscapeAt S p`, `Cut q`, `p < q < S`, then `stageJump reg ≤ q`, `posNext q = S`, and every `z ∈ [q, S)` has `¬PosCoreI z ∧ posNext z = S`. | **Lean-checked** |
| `not_interiorObstruction_of_stageJump_eq` | `stageJump reg = S → ¬InteriorObstruction reg`. | **Lean-checked** |
| `stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq` | `CutLimit S → stageJump reg = S → S = K`. | **Lean-checked** |
| `stageOneI_eq_leastCoreI_of_cutLimit_cofinal_posCoreI` | `CutLimit S → (∀ x < S, ∃ c, x < c ∧ c < S ∧ PosCoreI c) → S = K`. | **Lean-checked** |
| `signed_gap_of_stageJump_eq` | `stageJump reg = S → (S < K ↔ LastObstruction reg)`. | **Lean-checked** |

### Section 2: `ReplyMatrix` Head-to-Limit Reach & Cut-Free Gap

For any `m : ReplyMatrix reg S p xs l x q b Y B` (where `m.test : EscapeTest reg S p xs l x q` and `m.reply n : Reach (Y n) (B n)`):

| Theorem | Statement (informal) | Grade |
|---|---|---|
| `replyMatrix_reach_reply` | `∀ n, Reach p (B n)` (composing `m.test.head` with `m.reply n` via `Reach.trans`). | **Lean-checked** |
| `replyMatrix_reach_endpoint` | `Reach p b` (via `m.test.head`, `Reach.trim`, and the `b`-bound of `B n`). | **Lean-checked** |
| `replyMatrix_no_cut_between_head_and_endpoint` | `∀ c, p < c → c < b → ¬Cut c` (if `Cut c`, then `Cut.separates` against `Reach p b` contradicts `p < c < b`). | **Lean-checked** |
| `replyMatrix_posCoreI_head_of_between` | `∀ c, p < c → c ≤ b → PosCoreI c → PosCoreI p`. | **Lean-checked** |
| `replyMatrix_stageJump_le_q` | `stageJump reg ≤ q ∧ posNext q = S ∧ ∀ z, q ≤ z → z < S → ¬PosCoreI z ∧ posNext z = S`. | **Lean-checked** |

### Section 3: Exact `Cut` & Successor/Limit `TestLoss` Dichotomy at `replyCutoff`

For each row `i : ℕ` of a `ReplyMatrix`, `replyCutoff reg m i` is defined by well-founded minimization as the least `c` with `Y i < c ∧ ¬Local q (Y i) c`.

| Theorem | Statement (informal) | Grade |
|---|---|---|
| `replyCutoff_spec` | `Y i < replyCutoff reg m i ∧ replyCutoff reg m i ≤ B i ∧ ¬Local q (Y i) (replyCutoff reg m i)` and `Local q (Y i) z` for all `z ∈ [Y i, replyCutoff reg m i)`. | **Lean-checked** |
| `replyCutoff_not_local_from_q` | For every `z ∈ [q, replyCutoff reg m i)`, both `¬Local q z (replyCutoff reg m i)` and `¬Reach z (replyCutoff reg m i)`. | **Lean-checked** |
| `replyCutoff_is_cut` | `Cut (replyCutoff reg m i) ∧ First (replyCutoff reg m i) ∧ ¬PosCoreI (replyCutoff reg m i) ∧ posNext (replyCutoff reg m i) = S`. | **Lean-checked** |
| `replyCutoff_testLoss_between` | For every `z` with `q < z < replyCutoff reg m i`, there exists `t ∈ [z, replyCutoff reg m i)` with `TestLoss reg q S t` (`q < t < S ∧ UnitLoss reg q t ∧ Cut t`). | **Lean-checked** |
| `replyCutoff_succ_or_limit` | Either `∃ z, z ⋖ replyCutoff reg m i ∧ TestLoss reg q S z`, OR `(∀ z, ¬z ⋖ replyCutoff reg m i) ∧ LossCuts reg q (replyCutoff reg m i) ∧ CutLimit (replyCutoff reg m i) ∧ ¬CofinalSignedCopy reg (replyCutoff reg m i)`. | **Lean-checked** |

### Section 4: `LastCut` Threading/Separation, `EdgeArrays` Cofinal Positive Cores, and Class III Partition

| Theorem | Statement (informal) | Grade |
|---|---|---|
| `lastCut_threaded_and_separates` | Under `LastCut a S`: for all `b ∈ [a, S)`, `Threaded a b ∧ Reach a b ∧ Separates a (Set.Iic b)`; and if `¬Cut S`, then also `Threaded a S ∧ Reach a S ∧ Separates a (Set.Iic S)`. | **Lean-checked** |
| `edgeArrays_cofinal_posCoreI_of_lt` | Under `LastCut a S`, `r < S`, an `EdgeColumn` family cofinal in `r`, and `∀ u < r, PosCovers u S`: for every `t < r`, there exists `u ∈ (t, r)` with `PosCoreI u ∧ ¬Cut u ∧ u < stageJump reg`. | **Lean-checked** |
| `classIII_global_partition` | Under `hnp : ¬PosCoreI S`: `¬CutLimit S ∧ ¬InteriorObstruction reg ∧ LastObstruction reg ∧ (∃ a, LastCut a S) ∧ (∀ g, GreatestCut g → g ≠ S) ∧ stageJump reg ≤ posFailParam reg hnp ∧ posFailParam reg hnp < S`. | **Lean-checked** |

---

## 3. Remaining Obstructions to `S = K` (Assessment)

- **Interior branch (`CutLimit S` + `InteriorObstruction reg`):** By `stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq` and `replyMatrix_stageJump_le_q`, eliminating `InteriorObstruction reg` is equivalent to showing that `CutLimit S` cannot coexist with a `Cut q < S` (equivalently `stageJump reg < S`) carrying a `ReplyMatrix` whose `replyCutoff` cuts sit inside `(Y i, B i]` with `TestLoss reg q S` cofinal/immediate below each cutoff while `Reach p b` bridges the entire interval without any intermediate cut.
- **Last-cut branch (`LastObstruction reg`):** Split cleanly into Class II (`PosCoreI S ∧ LastCut a S`) and Class III (`¬PosCoreI S`, where `LastCut a S` and `stageJump reg ≤ posFailParam reg hnp < S` are forced by `classIII_global_partition`). Eliminating `LastObstruction reg` requires showing that `LastCut a S` with `EdgeArrays` / `RowArrays` / `Repair` cannot avoid `CoreI S` (or cannot exist at all).

---

## 4. Verification & Verbatim `#print axioms` Output

Command run via Desktop Commander:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureIObstructions.lean
```
Exit code: `0`, zero warnings, zero errors.

Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiClosureIObstructions.stageJump_eq_stageOneI_of_cofinal_posCoreI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.posCoreI_of_stageJump_eq_stageOneI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.escapeAt_stageJump_le_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.not_interiorObstruction_of_stageJump_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.stageOneI_eq_leastCoreI_of_cutLimit_cofinal_posCoreI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.signed_gap_of_stageJump_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyMatrix_reach_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyMatrix_reach_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyMatrix_no_cut_between_head_and_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyMatrix_posCoreI_head_of_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyMatrix_stageJump_le_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyCutoff_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyCutoff_not_local_from_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyCutoff_is_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyCutoff_testLoss_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.replyCutoff_succ_or_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.lastCut_threaded_and_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.edgeArrays_cofinal_posCoreI_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureIObstructions.classIII_global_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
