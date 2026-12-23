# CROSS-ROOT: Clause-by-Clause Decision Analysis of `RestK` and `OrdR`

- **Target**: Item #14 of `lanes/main/BLOCKED-OPUS56.md` (`ROADMAP.md` Queue -> CROSS-ROOT: `limit rows over chain bases (RestK: compared, not decided)`): decide `RestK` clause by clause and determine whether `decOrdR` can be closed unconditionally or which exact clauses resist and why.
- **Date**: 2026-12-23 (completed 15:29 CST)
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecide.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootRestDecide`, 1,882 lines, compiles cleanly against the repo as-is with 0 errors, 0 `sorry`, 0 `native_decide`, only `[propext, Classical.choice, Quot.sound]`).
- **Repository edits**: None (inbox-only delivery).

## Executive Summary & Scope Honesty

**Honest status**: `decOrdR` is **not** yet closed unconditionally. Instead, we have **unconditionally decided every auxiliary predicate and 13 of the 17 clauses of `Covered13`**, reduced a 14th (`TwiceClosing`) directly to `ClosingG`, and isolated the **exact 3 remaining clauses** (`ClosingG`, `ExprG`, `IndexG`)—together with the exact two mathematical obstructions inside their shared existential quantifier `(m, k, t : ℕ)`—that block an unconditional `DecidablePred RestK`.

Concretely, all of the following are **[Lean]**-checked:
1. **`CompositeInput`** (`decCompositeInput`): unconditionally decidable on valid ranked tapes via equivalence with `Cls compLeaf` (`compositeInput_iff_cls`).
2. **All 6 auxiliary predicates of `RestK`**: `SelfClosing` (`decSelfClosing`), `Chained` (`decChained`), `∃ n, goodBase U n = true` (`decGoodBase`), `GenBase` (`decGenBase`, via budget-normalization `synRebudget`/`wrdRebudget` collapsing `GenBase U ↔ (readG (rowsFuel U.length) (U.length + 1) U).isSome = true`), `ChainIn` (`decChainIn`), and `ReadIn` (`decReadIn`).
3. **13 of the 17 clauses of `Covered13` unconditionally decided**:
   - All 6 non-`TreeIn` syntactic/twin clauses: `SelfClosing`, `InnerC`, `EpsC`, `IndexClosing`, `ReaderClosing`, `ExprClosing`.
   - All 7 `TreeIn`-subsumed clauses: `InnerG`, `InnerW`, `EpsG`, `FixG`, `SameG`, `WordG`, `AllW`.
4. **14th clause (`TwiceClosing`) reduced to `ClosingG`** (`decTwiceClosing`): via `firstSome` fuel-collapse (`twiceTwin_exists_iff`), `TwiceClosing` is decidable given `DecidablePred ClosingG`.
5. **Exact reduction of `Covered13`, `RestK`, and `OrdR`** (`decCovered13_of`, `decRestK_of`, `decOrdR_of`): deciding `RestK` (and `OrdR` on valid ranked tapes) reduces **completely** to deciding the three existential-twin predicates `(ClosingG, ExprG, IndexG)`.
6. **Structural simplification of `OrdR`** (`ordR_iff_core`): the 7 `TreeIn`-subsumed clauses drop out of `OrdR` entirely (`WideK P ∨ RestK P ↔ WideK P ∨ RestCore P`).
7. **Rank-level bound on `m`** (`level_m_bound`): in the shared rank side-condition of `ClosingG`, `ExprG`, and `IndexG`, whenever the base rank `z` lies below `zr εF M`, any witness `(m, k)` satisfies either `m < M` (in the `zB ≤ z` branch) or `k = 0 ∧ p.lv4 = some m` (in the `lvOK` branch, fixing both `m` and `k` uniquely).

This result is **conditional** for `RestK` and `OrdR` as a whole (requiring `DecidablePred ClosingG`, `DecidablePred ExprG`, `DecidablePred IndexG`), and **unconditional** for every other component listed above.

---

## Clause-by-Clause Audit

### Auxiliary Predicates

| Predicate | Status | Grade | Key Mechanism |
|---|---|---|---|
| `CompositeInput P` (on valid ranked `P`) | **Decidable** | `[Lean]` | `compositeInput_iff_cls`, `decCompositeInput`: proved `CompositeInput P ↔ Cls compLeaf P` by induction on `Covered epsStep` and `CompositeInput`, then applied `decCls`. |
| `SelfClosing P` | **Decidable** | `[Lean]` | `selfClosing_iff`, `decSelfClosing`: `m < P.length` from `pb_len_ge`. |
| `Chained U` | **Decidable** | `[Lean]` | `chained_iff`, `decChained`: `k = 0` collapses to `pb epsStep m` (`m < U.length`); `k ≥ 1` bounds `srcSize s, m, k` by `U.length` via `seqB_len_ge_*` and `srcSize_le_im4`. |
| `∃ n, goodBase U n = true` | **Decidable** | `[Lean]` | `exists_goodBase_iff`, `decGoodBase`, `goodBase_fuel_spec`: collapses fuel `n` to computable `goodBaseFuel U`. |
| `GenBase U` | **Decidable** | `[Lean]` | `synRebudget`/`wrdRebudget`, `genBase_iff`, `decGenBase`: rebudgets any `Syn` proof to `U.length + 1` preserving `rows` and `desc`, then applies `leafG_enough`/`smallG_enough` to collapse to `(readG (rowsFuel U.length) (U.length + 1) U).isSome = true`. |
| `ChainIn P` | **Decidable** | `[Lean]` | `chainIn_iff`, `decChainIn`: splits on `RowOf` constructors; bounds `Src` via `srcSize_le_im4` and normalizes `SegE` via `segNorm`/`segNormOpt` into finite `segBySz`. |
| `ReadIn P` | **Decidable** | `[Lean]` | `readIn_iff`, `decReadIn`: `U = baseOf P`, `srcSize p ≤ P.length` from `withReader_len_ge`, uses `decGenBase` and `decChained`. |

### All 17 Clauses of `Covered13`

| # | Clause | `TreeIn`? | Status | Grade | Lean Witness / Notes |
|---|---|---|---|---|---|
| 1 | `SelfClosing` | No | **Decidable** | `[Lean]` | `decSelfClosing` |
| 2 | `InnerC` | No | **Decidable** | `[Lean]` | `decInnerC` (`U = (baseOf P).dropLast`; `k = 0` witnessed by `p = .seed, mp = 0`) |
| 3 | `EpsC` | No | **Decidable** | `[Lean]` | `decEpsC` (`U = baseOf P`; `e` normalized via `segNorm` into `segBySz [()] P.length`) |
| 4 | `IndexClosing` | No | **Decidable** | `[Lean]` | `decIndexClosing`: `firstSome_exists_iff` collapses `indexTwin P n` to `indexTwin P (indexFuel P)`; `indexTry_valid_ranked` supplies `Valid Q ∧ Ranked Q` for `decCompositeInput`. |
| 5 | `ReaderClosing` | No | **Decidable** | `[Lean]` | `decReaderClosing`: same `firstSome` fuel-collapse to `readFuel P` + `readTry_valid_ranked` + `decCompositeInput`. |
| 6 | `ExprClosing` | No | **Decidable** | `[Lean]` | `decExprClosing`: `segNorm` preserves both `den` (`segNorm_den`) and `ht` (`segNorm_ht`); collapses to `exprFuel P` + `exprTry_valid_ranked` + `decCompositeInput`. |
| 7 | `InnerG` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decInnerG` (`U = (baseOf P).dropLast`) |
| 8 | `InnerW` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decInnerW` (`U = (P.drop 3).take m`, `m ≤ P.length`) |
| 9 | `EpsG` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decEpsG` (`U = baseOf P`, `segNorm`) |
| 10 | `FixG` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decFixG` (`U = baseOf P`, `segNorm`) |
| 11 | `SameG` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decSameG` (`U = baseOf P`, `segNorm`) |
| 12 | `WordG` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decWordG` (`U = baseOf P`, `segNormOpt`) |
| 13 | `AllW` | Yes (`WideK`) | **Decidable** | `[Lean]` | `decAllW` (`U = baseOf P`, `segNormOpt`) |
| 14 | `TwiceClosing` | No | **Reduces to `ClosingG`** | `[Lean]` | `decTwiceClosing`: `twiceTwin_exists_iff` collapses `twiceTwin P n` to `twiceTwin P (twiceFuel P)`, leaving a single `ClosingG Q` query. |
| 15 | `ClosingG` | No | **Open** (`m` bounded) | `[Lean]` / `[hand]` | See Obstruction Analysis below. |
| 16 | `ExprG` | No | **Open** (`m` bounded) | `[Lean]` / `[hand]` | Same shared `(m, k, t)` existential as `ClosingG`. |
| 17 | `IndexG` | No | **Open** (`m` bounded) | `[Lean]` / `[hand]` | Same shared `(m, k, t)` existential as `ClosingG`. |

---

## Why `(ClosingG, ExprG, IndexG)` Resist Unconditional Decidability

All three clauses share the same outer structure: given `P`, the base `U = baseOf P` and source parameters `(p, q)` (plus `e` in `ExprG`, `r` in `IndexG`) are syntactically bounded by `P.length` exactly as in Sections 3–4, and `goodBase U n₀ = true` collapses to `goodBaseFuel U`. What remains is the existential over `(m, k, t : ℕ)` such that:
- `CompositeInput (stem ++ U)`, `CompositeInput (stem ++ gBase p m k)`, `CompositeInput (gSeq p q m k t)`, and `CompositeInput (twin p q ... m k)` (where `twin` is `gTwin`, `xTwin`, or `iTwin`),
- `z < y` (where `y` is the rank of `gSeq p q m k t`), and
- `zB ≤ z ∨ (lvOK p q m k = true ∧ a ≤ z)` (where `zB = rB εF a m k` is the rank of `stem ++ gBase p m k` and `a = p.term.rank εF`).

### What is settled (`[Lean]`)
- **The `lvOK` branch fixes both `m` and `k` uniquely** (`level_m_bound`): `lvOK p q m k = true` implies `k = 0 ∧ p.lv4 = some m`.
- **In the `zB ≤ z` branch, `m` is bounded by any `M` with `z < zr εF M`** (`level_m_bound`): since `zr εF (m + 1) ≤ rB εF a m k = zB ≤ z < zr εF M`, monotonicity of `zr εF` forces `m < M`. Since `CompositeInput (stem ++ U)` implies `z < sup_n (zr εF n)`, such an `M` always exists (and can be read off from the `CutAddr` of `stem ++ U`).

### The two exact obstructions (`[hand]`)
1. **Bounding `k` in the `zB ≤ z` branch (edge regime `L(p, m) ≤ z ∧ L(p, m) ≤ b`)**:
   - Fix `m < M` and let `L(p, m) = sup_k rB εF a m k`, where `a = p.term.rank εF` and `b = q.term.rank εF`.
   - If `z < L(p, m)`, then `zB = rB εF a m k ≤ z` strictly bounds `k` (since `k ↦ rB εF a m k` is strictly increasing to `L(p, m)`).
   - If `L(p, m) ≤ z` and `b < L(p, m)`, then once `k` is large enough that `b < rB εF a m k`, the rank of the step over `gBase p m k` stays below `rB εF a m (k + 1) < L(p, m) ≤ z`, so `y ≤ rank(gTwin) < z` fails `z < y`, again bounding `k`.
   - **Remaining obstruction #1**: when `L(p, m) ≤ z` **and** `L(p, m) ≤ b`, `zB ≤ z` holds for every `k : ℕ`, and `y > z` can also hold for every `k : ℕ`. While the repo's constructor lemmas (`closingG_led`, `closingG_chain`) never inhabit this regime (they always have `b < zB`), the syntactic definitions of `ClosingG`, `ExprG`, and `IndexG` do not exclude it. Deciding whether *some* `k` makes `CompositeInput (stem ++ gBase p m k) ∧ CompositeInput (gSeq p q m k t) ∧ CompositeInput (twin ... m k)` hold in this regime is an unbounded search over `k`.
2. **Eliminating `t` (coupling `CompositeInput (twin)` to `CompositeInput (gSeq p q m k t)`)**:
   - Even for fixed `(m, k)` (including in the `lvOK` branch where `m, k` are fixed!), `t : ℕ` is unboundedly quantified by `CompositeInput (gSeq p q m k t) ∧ z < rank(gSeq p q m k t)`.
   - Since `rank(gSeq p q m k t)` increases with `t` to `rank(twin p q ... m k)`, there is a threshold `t₀` with `z < rank(gSeq p q m k t)` for all `t ≥ t₀` whenever `z < rank(twin)`.
   - **Remaining obstruction #2**: to collapse `∃ t ≥ t₀, CompositeInput (gSeq p q m k t)` to a single check (e.g. `t = t₀`), one needs a lemma that `CompositeInput (twin p q ... m k)` implies `CompositeInput (gSeq p q m k t)` for sufficiently large `t` (or all `t`). For `Reaches (family epsStep n) (twin)`, this holds because `gSeq` is reached along the chain cone below `twin`; however, `CompositeInput` also includes `Covered epsStep`, `Pure`, `Assembled`, and their `add`/`times`/`back` closure, so one must either rule out non-`Reaches` derivations of `CompositeInput` on `gTwin`/`xTwin`/`iTwin` or tighten the definitions of `ClosingG`/`ExprG`/`IndexG` (which would also trivially resolve Obstruction #1 if `b < zB` or `k`-boundedness were part of the clause definition).

**Conjecture (`[conj]`)**: Replacing the `RestK` leaf in `OrdR` by the trimmed `RestCore` (already proved equivalent in `ordR_iff_core`) and replacing the three existential-twin clauses `ClosingG`/`ExprG`/`IndexG` by their chain-inhabited (`b < zB`, `Reaches`-witnessed) forms would preserve coverage of all targets constructed by `closingG_led`/`closingG_chain` while making `RestK` and `OrdR` unconditionally decidable.

---

## Lean Verification & Exact `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootRestDecide.lean
```
Result: exit 0, 0 errors, 0 `sorry`, 0 `native_decide`.

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decCompositeInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decSelfClosing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decChained' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decGoodBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decGenBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decChainIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decReadIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerC' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decEpsC' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decIndexClosing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decReaderClosing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decExprClosing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decInnerW' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decEpsG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decFixG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decSameG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decWordG' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decAllW' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decTwiceClosing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decCovered13_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decRestK_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.decOrdR_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.ordR_iff_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootRestDecide.level_m_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
