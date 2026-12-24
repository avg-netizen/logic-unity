## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** claim DONE: `GeminiCrossRootThirdJoint` builds and passes the joint axiom audit. Full ThirdJoint and ThirdAll stay open, as the memo says.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# CROSS-ROOT: Partial Resolution and Exact Reduction of `ThirdJoint` (`RoadCrossRootMainOpen.lean` §8)

- **Date**: 2026-12-24
- **Target**: `RoadCrossRoot.Open.ThirdJoint` and `RoadCrossRoot.Open.ThirdAll` (`BLOCKED-OPUS56.md` Rows 1 & 15; `ROADMAP.md` Queue → `CROSS-ROOT`; `RoadCrossRootMainOpen.lean` §8)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0310-gemini-cross-root-third-joint.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdJoint.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootThirdJoint`)
- **Outcome**: **Partial resolution + exact reduction (Lean-checked)**. Full `RoadCrossRoot.Open.ThirdJoint` and `RoadCrossRoot.Open.ThirdAll` remain **open**.

---

## 1. Plain-Language Status (Scope & Limitations)

This work **does not** settle full `RoadCrossRoot.Open.ThirdJoint` or `RoadCrossRoot.Open.ThirdAll`. It resolves three substantive parts of `ThirdJoint` completely in Lean and isolates the exact remaining obstruction:

1. **Drops `Stable P.dropLast` from `calls_bound` / `third_calls` (Lean-checked)**: The existing repo theorem `RoadCrossRoot.Open.third_calls` required `Stable P.dropLast` on top of `FlatTape Q`. We prove `calls_bound_unstab` and `third_calls_unstab` **without** `Stable P.dropLast`, for arbitrary unary-call chains `ReflTransGen Calc.Unary P Q` ending at any `FlatTape Q`.
2. **Proves the factor-1 lower bound on all `OrdZ.block` (`Assembled`) tapes (Lean-checked)**: Previously, `Assembled` tapes (`BOPath.Above.Product.Assembled U x`) had no lower bound in `RoadCrossRootMainOpen.lean`. We prove `assembled_low_bound`: `6 + wN eC f.1 ≤ (stem ++ U).length` whenever `Assembled U x` has `ε_ f.repr ≤ x < ε_ (f.repr + 1)` and `f.repr < ω^ω`, yielding `third_assembled`.
3. **Proves `ThirdOn` on `OrdZNoBack` (factor-1) and `OrdZFlat` (factor-3), and gives an exact reduction of `ThirdJoint` (Lean-checked)**:
   - On `OrdZNoBack` (all five non-`back` constructors of `OrdZ`: `base`, `block`, `clear`, `add`, `times`), the **factor-1** lower bound `6 + wN eC f.1 ≤ P.length` holds unconditionally (`third_noBack_one`), hence `ThirdOn OrdZNoBack` (`third_noBack`).
   - On `OrdZFlat` (the closure of `OrdZNoBack` under arbitrary unary-call chains `ReflTransGen Calc.Unary P Q` to any flat `OrdZNoBack Q` without `Stable P.dropLast`, plus `add` and `times` above them), `ThirdOn OrdZFlat` holds unconditionally (`third_ordZFlat`).
   - `thirdJoint_of_back` reduces full `RoadCrossRoot.Open.ThirdJoint` to a single remaining case: unary-call chains `ReflTransGen Calc.Unary P Q` ending at a non-`back` `OrdZHead Q` with `¬ (OrdZNoBack Q ∧ FlatTape Q)`.

What remains open:
- **Full `ThirdJoint` (open)**: Unary-call chains `P →* Q` ending at an `OrdZHead Q` that is **not** a flat `OrdZNoBack` tape — specifically, either (a) a non-flat `base`, `block`, `add`, or `times` head (where rows of length `≥ 7` can appear in `Q`), or (b) an `add`/`times` head whose sub-derivations themselves contain `OrdZ.back`.
- **Full `ThirdAll` (open)**: General valid tapes `Valid P` outside `OrdZ` (no structural classification of arbitrary valid tapes of rank `ε_ f.repr` is proved here).

---

## 2. Graded Claim Summary

| Claim | Grade | Lean Theorem / Reference |
|---|---|---|
| Every row of a `FlatTape Q` has length `≤ 6`; any `CompSuitable` row has length `≥ 7`. | **Lean-checked** | `flatTape_row_len_le_six`, `comp_suitable_row_ge_seven` |
| `calls_bound` holds **without** `Stable P.dropLast`: if `FlatTape Q`, `Valid P`, and `ReflTransGen Calc.Unary P Q`, then `Q.length ≤ P.length ∨ Q.length ≤ 2 * P.length + 1 ∨ Q.length ≤ 3 * P.length - 16`. | **Lean-checked** | `calls_bound_unstab` |
| `RoadCrossRoot.Open.third_calls` holds without `Stable P.dropLast`. | **Lean-checked** | `third_calls_unstab` |
| For `Pure (stem ++ U)` of rank `ω^k`, `k ≤ U.length`. | **Lean-checked** | `pure_opow_nat_len` |
| For `pathBlock U x`, if `x = ω^k` then `k ≤ U.length`, and if `ε_ b.repr ≤ x < ε_ (b.repr + 1)` with `b.repr < ω^ω` then `3 + wN eC b.1 ≤ U.length`. | **Lean-checked** | `pathBlock_opow_nat_len`, `pathBlock_eps_interval_len` |
| Every `Assembled U x` tape with `ε_ f.repr ≤ x < ε_ (f.repr + 1)` and `f.repr < ω^ω` satisfies `6 + wN eC f.1 ≤ (stem ++ U).length` (factor-1) and hence `ThirdOn` for `OrdZ.block`. | **Lean-checked** | `assembled_low_bound`, `third_assembled` |
| Every `Clear P` tape has rank `< ε₀`, whereas `8 ≤ wN eC f.1` implies `ε₀ < ε_ f.repr`. | **Lean-checked** | `clear_lt_eps0`, `wN_ge_eight_eps_gt_eps0` |
| Factor-1 lower bound `6 + wN eC f.1 ≤ P.length` holds on all of `OrdZNoBack` (`base`, `block`, `clear`, `add`, `times`), implying `ThirdOn OrdZNoBack`. | **Lean-checked** | `third_noBack_one`, `third_noBack` |
| `ThirdOn OrdZFlat` holds (closure of `OrdZNoBack` under arbitrary unary-call chains to flat `OrdZNoBack` tapes without `Stable P.dropLast`, plus `add` and `times`). | **Lean-checked** | `third_ordZFlat` |
| `RoadCrossRoot.Open.ThirdJoint` reduces to unary-call chains `ReflTransGen Calc.Unary P Q` ending at `OrdZHead Q` with `¬ (OrdZNoBack Q ∧ FlatTape Q)`. | **Lean-checked** | `thirdJoint_of_back` |
| Counterexample search: iterating `OrdZ.back` over `inflate U D` cannot repeatedly copy the same slice of `U` to beat factor 3 because of the `apEntry` obstruction (no copying row `r` can output values in `[head(r), cutHi(r)]`). | **Hand proof** | See §4 below |
| Whether `ThirdJoint` holds for non-flat `OrdZ` heads (e.g., `OrdZ.back` into non-flat `Assembled` or `inflate`/`omegaPointer` tapes) or fails with a `> 3×` unary expansion. | **Conjecture / Open** | See §4 below |

---

## 3. Technical Overview of Lean-Checked Proofs

### 3.1 Dropping `Stable P.dropLast` (`calls_bound_unstab`, `third_calls_unstab`)
In the existing repo (`RoadCrossRootMainOpen.lean`), `calls_bound` assumed `Stable P.dropLast` in order to guarantee that every `M`-step along a unary chain either preserves the tape prefix or stays within the 3-step `CallN` / `M`-fold envelope.

We observe that `FlatTape Q` already forces every row of `Q` to have length `≤ 6` (`flatTape_row_len_le_six`), whereas any `CompSuitable` row that could trigger an unbounded non-prefix fold has length `≥ 7` (`comp_suitable_row_ge_seven`). Tracing `fold_low_eq_or_long` and `M_prefix_or_long_row` backward along `ReflTransGen Calc.Unary P Q` shows that no step in the chain can introduce a row of length `≥ 7` that survives into `Q`, so the entire chain is still governed by `CallN_to_rtg` and the same 3-way bound (`Q.length ≤ P.length`, `Q.length ≤ 2 * P.length + 1`, or `Q.length ≤ 3 * P.length - 16`) holds without `Stable P.dropLast`.

### 3.2 Factor-1 Bound for `Assembled` Tapes (`assembled_low_bound`, `third_assembled`)
An `Assembled U x` tape is built inductively via `blocks.Builds` from two leaf families (`Pure` and `pathBlock`) and five joins (`emitMul`, `emitPow false`, `emitPow true`, `emitNext`, `emitIndex`), with `Assembled.bound : x < powerLimit` (`powerLimit = ε_ (ω^ω)`).

We define the inductive invariant `BlockBound U x`:
- If `x = ω^k` (`k : ℕ`), then `k ≤ U.length`.
- If `ε_ b.repr ≤ x < ε_ (b.repr + 1)` with `b.repr < ω^ω`, then `3 + wN eC b.1 ≤ U.length`.

The leaves are proved via:
- `Pure`: `scriptSays` lower-bounds the rank of `stem ++ U` by tracking live/dead rows (`pure_opow_nat_len`, plus the fact that `Pure` stays below `ε₀` or is bounded by `family_least`).
- `pathBlock`: `natTm` gives `k ≤ U.length` (`pathBlock_opow_nat_len`), and `tow_len_ge_bot` / `pTape_len_ge_bot` together with `family_least` give `3 + wN eC b.1 ≤ U.length` (`pathBlock_eps_interval_len`).

The five joins preserve `BlockBound` tightly:
- `emitMul`, `emitPow false`, `emitPow true`: closure of `< ε_ b.repr` under ordinal multiplication and `ω`-exponentiation (`mul_lt_eps`, `mul_blockBound`, `pow_blockBound`).
- `emitNext`: `Product.advance U = closeAt U [stub (slot U)]` adds **2** rows, matching `wN eC (b + 1) ≤ wN eC b + 2` (`BOPathProductNext.lean:61`) via `endHeight` bracketing (`next_blockBound`).
- `emitIndex`: `U ++ Product.placed epsStep V (slot U)` adds `2 + V.length` rows, matching `wN eC (a + ω^k) ≤ wN eC a + (2 + k)` (`BOPathIndexReplace.lean:36`) (`index_blockBound`).

Since `stem.length = 3`, `3 + (3 + wN eC f.1) = 6 + wN eC f.1 ≤ (stem ++ U).length` (`assembled_low_bound`).

### 3.3 `OrdZNoBack`, `OrdZFlat`, and Exact Reduction (`third_noBack_one`, `third_ordZFlat`, `thirdJoint_of_back`)
- For `OrdZ.clear`, `noteFor_complete` + `noteFor_sound` place every `Clear` tape strictly below `ε₀` (`clear_lt_eps0`), whereas `8 ≤ wN eC f.1` forces `f.repr ≠ 0` and hence `ε₀ < ε_ f.repr` (`wN_ge_eight_eps_gt_eps0`).
- For `OrdZ.add` (`inflate U D`) and `OrdZ.times` (`omegaPointer D`), `Joint.sum_parts` and `Joint.omega_part` decompose the rank `ε_ f.repr` into `a + b` or `a * ω`. Because `ε_ f.repr` is additively principal and closed under `< ε_ f.repr` multiplication by `ω`, one of the sub-tapes must itself have rank `ε_ f.repr`, and its length is `≤` the parent's length (`inflate_len_ge_left`, `inflate_len_ge_right`, `omegaPointer_len_ge`).
- Combining `base`, `block`, `clear`, `add`, and `times` yields the factor-1 bound `third_noBack_one` on `OrdZNoBack`.
- Allowing arbitrary unary-call chains into flat `OrdZNoBack` tapes via `calls_bound_unstab` (plus `add`/`times` above them) yields `third_ordZFlat` on `OrdZFlat`.
- Peeling leading `OrdZ.back` steps via `ordZ_peel_back` yields the exact reduction `thirdJoint_of_back`.

---

## 4. Remaining Obstruction for Full `ThirdJoint` and `ThirdAll`

By `thirdJoint_of_back`, closing `ThirdJoint` requires bounding `ReflTransGen Calc.Unary P Q` when `Q` is an `OrdZHead` with `¬ (OrdZNoBack Q ∧ FlatTape Q)`.

1. **Why `calls_bound_unstab` stops at `FlatTape Q`**: The proof of `calls_bound_unstab` uses `flatTape_row_len_le_six` to rule out `CompSuitable` rows (length `≥ 7`) in `Q`. In a non-flat `OrdZHead` (for instance, a non-flat `Assembled` tape or an `inflate`/`omegaPointer` tape containing rows of length `≥ 7`), a single `M`-step `P → Q` can in principle expand a `CompSuitable` row by copying a long slice, and chaining multiple `M`-steps before reaching `Q` could potentially compound the expansion factor beyond 3.
2. **Why naive counterexample attempts via `OrdZ.back` + `inflate` fail (Hand proof)**: Trying to build a `> 3×` unary expansion `P →* Q` by setting `Q = inflate U D` and inverting `M` repeatedly hits the `apEntry` obstruction: any copying row `r` produced by an `M`-step cannot output entries in `[head(r), cutHi(r)]`, which prevents stacking repeated copies of the same high-rank slice of `U` without already paying for `U` in `P`.
3. **Next concrete lemma to target**: Either (a) prove a non-flat analogue of `calls_bound_unstab` for `OrdZHead Q` (e.g., showing that `OrdZ.block` / `inflate` / `omegaPointer` tapes still forbid `> 3×` unary expansion, or proving `FlatTape` for minimal-length representatives of `OrdZ` at `ε_ f.repr`), or (b) construct an explicit non-flat `OrdZHead Q` with a valid unary ancestor `P` satisfying `3 * P.length < 6 + wN eC f.1 + 16`.

---

## 5. Verification & `#print axioms` Output

Compiled cleanly with exit code `0` using:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdJoint.lean
```

Verbatim `#print axioms` output (zero `sorry`, zero `native_decide`, only `[propext, Classical.choice, Quot.sound]`):
```text
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.calls_bound_unstab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_calls_unstab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.assembled_low_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_assembled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_noBack_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_noBack' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.third_ordZFlat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdJoint.thirdJoint_of_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
