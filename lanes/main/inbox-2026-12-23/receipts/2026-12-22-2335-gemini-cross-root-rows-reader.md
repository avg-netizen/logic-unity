# CROSS-ROOT: Raw-Tape Reader, Words-Between-Rows Rank Invariance, and Joint Translator Extension for `RoadCrossRootSameRank.rows_rank`

- **Date**: 2026-12-22 23:35 CST
- **Target**: Queue — CROSS-ROOT (Components 3, 4, 6): the two open items explicitly noted in `ROADMAP.md` and `lanes/main/agents-2026-12-22/cross-root-same/NOTE.md` for `RoadCrossRootSameRank.rows_rank`:
  1. A sound-and-complete raw-tape reader that finds the base, word, cut, enclosing starts, and row targets in a raw tape of `rows_rank`, plus walk-name compilation and joint-translator integration.
  2. Words between such rows at the level of ranks (lifting `Moves.every_exp` to tape-level `Block` and `Reads` theorems).
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowsReader.lean` (`LogicUnity.CrossRepo.GeminiCrossRootRowsReader`, 1,574 lines; compiles with `/srv/vault/projects/gemini-mcp/bin/lean -j2` with exit code 0, zero warnings/errors, no `sorry`, no `native_decide`, standard axioms only).
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2335-gemini-cross-root-rows-reader.md`

## Summary of Results

All claims below are graded **[lane]** (Lean-checked in `GeminiCrossRootRowsReader.lean`) unless referencing repo theorems graded **[Lean]**.

### 1. Computable Start-List Extractor (`startsA`, `opensS`, `opensR`, `markS_opens`) [lane]
- `RoadCrossRootSameRank.rows_rank` [Lean] stated the rank using an existentially quantified level map `L : ℕ → Lvl` and `opens m.1 L j`.
- We define computable extractors `startsA : Wd → List Dir → Bool → ℕ → List ℕ`, `opensS : Wd → List Dir → ℕ → List ℕ`, and `opensR e p j := (opensS e p j).reverse` directly on the word syntax `(e, p)` and starting slot `j`.
- **`markS_opens`** [lane] strengthens `Wd.markS` [Lean] by proving `∀ j, opens m.1 L j = opensR e p j`.
- **`opensS_len`** [lane], **`opensS_strict`** [lane], **`opensS_ge`** [lane], and **`opensS_rev_nodup`** [lane] prove that `opensR e p j` has length `m.1 + 2`, consists of strictly decreasing slots `≥ j` (hence nonzero for `j = slot B.rows ≥ 3`), and is duplicate-free (`Nodup`).
- **`opensS_dep`** / **`opensS_cap_of_dS`** [lane] show that wrapping an already-`dS`-marked word in `.cap` preserves `opensS` cleanly, matching `Wd.dS_cap` [Lean].

### 2. Exact Descriptions for `rows_rank` Tapes (`rows_rank_opens`, `rows_reads`, `rows_reads_eps`) [lane]
- **`rows_rank_opens`** [lane] restates `RoadCrossRootSameRank.rows_rank` [Lean] with no existential `L, b, l`: the tape is written explicitly via `opensR w p (slot B.rows)`.
- **`opAmt_opn_mul`** [lane] and **`rowE_pos`** [lane] show that `0 < rowE m.1 m.2 r` implies `opAmt .opn (cnfMulPow c (rowE m.1 m.2 r)) = some (cnfMulPow c (rowE m.1 m.2 r))` unconditionally.
- **`rows_reads`** [lane] connects `rows_rank_opens` directly to `finS .opn k D (cnfMulPow c (rowE m.1 m.2 r))` via `finS_reads` [Lean], requiring **no new `Desc` constructor**. For the `ε`-step (`s = .eps`), **`rows_reads_eps`** [lane] shows `finS` always succeeds whenever `c.isEmpty ≠ true`.

### 3. Words Between Rows at the Tape Level (`words_rows_rank`, `words_rows_reads`) [lane]
- **`words_rows_rank`** [lane] lifts `Moves.every_exp` [Lean] (plus `Moves.closes` for `u` trailing rows to the outermost start `m.1 + 1`) to a tape-level `Block` theorem: for any `mid : List Post`, `t ≤ m.1`, and `u : ℕ` where all `.inl` targets in `mid` are `≤ m.1 + 1` and all `.inr mw ∈ mid` satisfy `∀ r, mw.1.2 r ≤ h r` (where `Moves w.den h`), the tape
  `B.rows ++ (w.den j ++ poR (opensR w p j) (.inl 0 :: (mid ++ [.inl t] ++ (List.replicate u (m.1 + 1)).map .inl)) (j + (w.den j).length))`
  has the **exact same** `Block` rank as deleting every word in `mid`, leaving the row list `r = skR mid ++ [t] ++ List.replicate u (m.1 + 1)` with exponent `rowE m.1 m.2 r`.
- **`words_rows_reads`** [lane] lifts this invariance to `Reads _ E` for `finS .opn sk D (cnfMulPow c (rowE m.1 m.2 r)) = some E`.

### 4. Sound-and-Complete Raw-Tape Reader (`parseTargets`, `rdAO`, `rdTO`, `readRows`, `readRows_iff`) [lane]
- **`findTarget`** and **`parseTargets`** [lane] decode a raw row suffix `R` against `os = opensR w p j` by matching `nodeRow (os.getD t 0) p = x`. Using `nodeRow_getD3` and `opensS_rev_nodup`, **`parseTargets_sound`** and **`parseTargets_complete`** prove exact invertibility: `parseTargets os p (poR os (r.map .inl) p) = some r`.
- **`rdAO`** and **`rdTO`** [lane] are continuation-passing readers for `(Wd.dep, startsA)` and `(Wd.dS, opensR)` that pass `(os, (d, z), c)` directly to a continuation `cont`—eliminating `d` loops, `z` loops, and start-list enumeration—proved sound (**`rdAO_tree`**, **`rdTO_tree`**) and complete (**`rdAO_complete`**, **`rdTO_complete`**).
- **`readRows n U`** [lane] splits `U` into base `B_rows` (parsed by `treeD n`), word `W` (parsed by `rdTO` with `wordT n (treeD n)`), and row suffix `R` (parsed by `parseTargets`), and checks `0 :: r` and `finS .opn x.key D (cnfMulPow c (rowE mn.1 mn.2 r))`.
- **`readRows_iff`** [lane]: at every leaf budget `n : ℕ`, `readRows n U = some E ↔ RowsAt n U E`, using `Wd.occ` [Lean] to guarantee that the outer step key `k` always appears in `cands` with no extra syntactic hypothesis, and `Reads.unique` [Lean] to handle any parse ambiguity.

### 5. Walk-Name Compiler, Joint Translator Extension, and Kernel-Checked Depth-2 Witness [lane]
- **`readRowsG`**, **`RowsBase`**, **`RowsIn`**, and **`rowsC`** [lane] lift `readRows` to a fuel-monotone raw-tape walk-name compiler via `nameC` [Lean], with **`rowsC_sound`** and **`rowsC_settles`**.
- **`allZR`**, **`WideZR := WideZ ∨ RowsIn`**, and **`nameZR := nameJ allZR`** [lane] extend `RoadCrossRoot.Joint.nameZ` [Lean] with **`nameZR_sound`**, **`nameZR_total`** (every target in `JointInput WideZR` receives a gap-free walk name), and **`translator_restZR`** (exact prime-part residual).
- **Concrete depth-2 intermediate-start witness** (`exWord`, `exPath = [.c, .r, .c]`, `exTargets = [1, 2, 1]`, `exBase = .leaf (mRows epsStep) 0`, `exTape`) [lane]: `exTargets` ends at the intermediate enclosing start `1` (neither the cut `0` nor the outermost start `2`, hence outside both `RoadCrossRootRepLaw` and `.mk`), and **`exTape_in_rowsBase`** and **`exTape_readRows_isSome`** verify in the kernel that `readRows 0 exTape` succeeds.

## Plain-Language Limitations & Open Scope

1. **Syntactic class & leaf budget**: `readRows_iff` is exact for the syntactic class `RowsAt n` (a `Tr` base at leaf budget `n`, a `Wd` word at leaf budget `n` with `w.dS p = some m`, and a pure list of rows `0 :: r` targeting `opensR w p (slot B.rows)` accepted by `finS .opn`). It does **not** extend `Tr` recursively to allow `RowsAt` tapes as sub-bases inside further `Tr` constructors (one layer over `treeD n`, matching how `RoadCrossRootSameRank.rows_rank` is stated; recursive nesting would require extending `Tr`/`readT` itself).
2. **Words between rows are not yet parsed by `readRows`**: `words_rows_rank` and `words_rows_reads` establish the rank and `Desc` invariance for arbitrary `h`-bounded words between rows at the tape level, but `readRows` itself parses pure row suffixes (`(0 :: r).map .inl`), not interleaved words between rows. Parsing interleaved `h`-bounded words would require a syntactic/computable certificate for `mw.1.2 r ≤ h r` on raw sub-tapes.
3. **No runtime/fuel bound**: `nameZR_total` proves eventual halting (`∃ N, ∀ fuel ≥ N, ...`) without a quantitative fuel bound, and `translator_restZR` remains relative to the prime-part residual outside `WideZR` (it does not prove rank existence `∀ P, Valid P → Ranked P`).

## Verbatim `#print axioms` Output

Run via `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowsReader.lean` (exit code `0`, zero warnings, zero errors):

```text
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.markS_opens' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rows_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.words_rows_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.words_rows_reads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.readRows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rowsC_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.rowsC_settles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.nameZR_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.nameZR_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.translator_restZR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.exTape_in_rowsBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowsReader.exTape_readRows_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
