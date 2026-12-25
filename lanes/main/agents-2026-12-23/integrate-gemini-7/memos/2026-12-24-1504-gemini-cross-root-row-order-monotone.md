# CROSS-ROOT (Row 18): A Computable Structural WQO Monotone for the Rank on All of `OrdA` (Beyond `OrdP`, `OrdW`, `OrdK`, and `OrdC`)

- **Date**: 2026-12-24
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1504-gemini-cross-root-row-order-monotone.md`
- **Target**: Row 18 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CROSS-ROOT`: an order read from the rows on all valid tapes, and whether another decidable structural WQO monotone for the rank exists beyond `OrdP` and `OrdW`; `cross-root/STATE.md` stage 2c).
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowOrderMonotone.lean` (`LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone`)
- **Verification command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowOrderMonotone.lean` (exited 0, zero errors, zero warnings, zero `sorry`, zero `native_decide`).

---

## 1. Main Result

We construct a computable syntactic parser `parseA : ℕ → Pat → Option ATree`, a Boolean Kruskal-style tree embedding `ATree.le : ATree → ATree → Bool`, and the induced structural covering relation `covA` (with fuel-bounded computable counterpart `covAF : ℕ → Pat → Pat → Option Bool`) on the full joint class **`OrdA`** (`JointInput WideA`), which strictly extends `OrdP`, `OrdW`, `OrdK`, and `OrdC` and attains all ordinals below `height εF`.

| Claim | Grade | Lean Theorem(s) |
|---|---|---|
| `covA` is reflexive on `OrdA` | **Lean-checked** | `covA_refl` |
| `covA` is transitive on `OrdA` | **Lean-checked** | `covA_trans` |
| `covA` is a well-quasi-order on all of `OrdA` | **Lean-checked** | `covA_wqo` |
| `covA` is monotone for the rank on all of `OrdA` (no `< C` bound, no `NoV`, no `NamesC`/`NamesA`) | **Lean-checked** | `covA_rank` |
| `parseA` is unconditionally sound on every tape (valid + exact rank evaluation) | **Lean-checked** | `parseA_sound` |
| `parseA` is complete on all of `OrdA` for all sufficiently large fuel `k` | **Lean-checked** | `parseA_complete` |
| `covAF` is unconditionally sound on all pairs of tapes | **Lean-checked** | `covAF_sound` |
| `covAF` halts on every pair in `OrdA` for all sufficiently large fuel `k` | **Lean-checked** | `covAF_halts` |
| `OrdA` strictly extends `OrdP`, `OrdW`, `OrdK`, and `OrdC` (`newA ∈ OrdA \ (OrdW ∪ OrdC)`) | **Lean-checked** | `ordA_beyond_ordW_ordC` |

---

## 2. Construction Overview

1. **Three-kind leaf algebra (`ALeaf`)**:
   Every leaf of an `OrdA` derivation falls into one of three kinds, each equipped with a decidable, reflexive, transitive, rank-monotone WQO:
   - `.wide (t : Wide.Tm)` (`t.Nf`): from `OrdW` (`Clear`, `TreeBase`, `Assembled`, `WideT`, `mixed`, `pure`) via `valWF` + `Wide.back`, ordered by `Wide.Tm.le` (`Wide.Tm.le_refl`, `Wide.Tm.le_trans`, `Wide.Tm.le_val`, `Wide.Tm.le_wqo`).
   - `.gap (A : Compose.Tm)`: from `gapT` (value `ω ^ A.val`), ordered by `tmLe` (`tmLe_refl`, `tmLe_trans`, `tmLe_val`, `tmLe_of` + `smR_wqo`).
   - `.cone (P : Pat)` (`InCh P`): from `endpointQ` / `ConeB`, ordered by `¬ Dl Q P` (decidable via `DecidableRel Dl`; on `InCh`, `¬ Dl Q P ↔ Reaches Q P`, which is reflexive, transitive, rank-monotone with no `< C` bound via `rank_dl`, and WQO via `relA_wqo`).

   By the 3-way pigeonhole principle (`inf_of_three`), the disjoint union `ALeafG` is a WQO (`ALeafG.le_wqo`).

2. **7-constructor expression tree (`ATree`)**:
   Internal constructors correspond to the exact ordinal-building operations of `BlkA` and `JointInput`:
   - Block layer: `.mul u v` (`x * y`, with `1 ≤ x, y`), `.pow u v` (`x ^ y`, with `1 < x`, `1 ≤ y`), `.self u` (`x ^ x`, with `1 < x`).
   - Joint layer: `.add u v` (`x + y`), `.times u` (`x * ω`), `.back0 u` (`x`), `.back1 u` (`x + 1`).

   Every constructor is both **inflationary** (`u ≤ f(u, v)`, `v ≤ f(u, v)`) and **weakly monotone** in its arguments, using `block_one_le` (`1 ≤ x`) and `block_one_lt` (`1 < x` for non-empty blocks via `Block.large`). Therefore Kruskal-style tree embedding `ATree.le` is simultaneously:
   - a reflexive, transitive quasi-order (`ATree.le_refl`, `ATree.le_trans`),
   - a WQO via `RnRespectingForestWQO.gTree_wqo 7` (`ATree.le_wqo`), and
   - monotone for exact ordinal evaluation `ATree.Eval` (`ATree.le_eval`).

3. **Computable syntactic parser (`parseBlk`, `parseA`)**:
   - `parseBlkLeaf` / `parseBlk` parses `BlkA` blocks using only syntactic row checks (`descT`, `asmI`, `rdF`, `valWF`, `gapT`, `formOK`, `endpointQ`, `Calc.ready`, `product`/`layer 1` cuts).
   - `parseALeaf` / `parseA` parses `OrdA` tapes using `valid_iff_syntax`, `backA` (`childOf`), `sumA` (`inflate` + `stableOK` + `isolatedOK`), `omegaA` (`omegaPointer`), and `parseALeaf` (`valWF`, `endpointQ`, `parseBlk`).
   - Soundness (`parseA_sound`) holds unconditionally for every tape `P` (not restricted to `OrdA`), and completeness (`parseA_complete`) holds for all `P ∈ OrdA` at all sufficiently large fuel `k`.

---

## 3. Honest Scope & What Remains Open

Per standard #5, we state plainly what this result does **not** settle:

1. **Domain is `OrdA`, not all `Valid` tapes**: `covA` resolves the `cross-root/STATE.md` stage 2c question ("a structural WQO beyond `OrdP` and `OrdW`") on the full currently formalized joint class `OrdA` (strictly beyond `OrdP`, `OrdW`, `OrdK`, and `OrdC`). It does **not** settle Row 18's broader ambition of an order on *all* `Valid` tapes outside `OrdA` (where no structural classification is yet available in the repo).
2. **Syntactic-parse WQO, not a direct row-to-row embedding**: Like `covW` on `OrdW`, `covA` is defined by syntactically parsing rows into `OrdA` constructors rather than by a direct row-subsequence / `gap_rows` embedding without parsing. (As established in `agents-2026-12-23/check-row-order/NOTE.md` and `GeminiCrossRootRowOrder.lean`, naive `gap_rows` embeddings fail rank monotonicity already on `OrdZ`.)
3. **Fuel parameter in `covAF` vs `Nat.find` in `covA`**: `covAF k P Q : Option Bool` is completely computable and sound on all pairs, halting for `k ≥ max N M` on `OrdA`. Because `valWF` is fuel-indexed without an explicit primitive-recursive fuel bound in the repo, the total function `covA` on `OrdA` uses `Nat.find (parseA_exists p)` to select a halting fuel.
4. **Quasi-order, not a linear order**: Leaves of different kinds (`.wide`, `.gap`, `.cone`) are incomparable under `ALeaf.le`, so `covA` is a WQO (no infinite antichains, no infinite strictly descending chains) rather than a total rank comparator. Unlike `cmpJ` (which does not halt on all pairs of `OrdC` or `OrdA`), `covAF` halts on all pairs of `OrdA`.

---

## 4. `#print axioms` Output

Exact output from `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRowOrderMonotone.lean`:

```text
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covA_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covA_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covA_wqo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covA_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.parseA_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.parseA_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covAF_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.covAF_halts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone.ordA_beyond_ordW_ordC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
