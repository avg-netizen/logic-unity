# CROSS-ROOT (Row 15): Sharp Two-Call Length Bound and the `L = 15` One-Call Barrier

- **Date:** 2026-12-24
- **Target:** Row 15 of `lanes/main/BLOCKED-OPUS56.md` (Queue target `CROSS-ROOT` in `ROADMAP.md`, `ThirdJoint` / `ThirdAll`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-2154-gemini-third-two-calls.md`
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdTwoCalls.lean` (module `LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls`, compiles cleanly against the repo as-is with exit code 0, zero warnings, no `sorry`, no `native_decide`)

---

## 1. Executive Summary & Claim Grades

| # | Claim | Grade | Lean Theorem / Reference |
|---|-------|-------|--------------------------|
| 1 | **Unconditional sharp two-call bound**: For every valid tape `P` and two-call chain `P → P' → Q` into `TreeIn Q` (flat or non-flat, any rank), `Q.length + 9 ≤ 4 * P.length`. | **Lean-checked** | `treeIn_two_calls_four` |
| 2 | **Intermediate tape structure**: In any two-call chain `P → P' → Q` into `TreeIn Q`, every row of `P'.dropLast` has length `≤ 6` and `P'.length + 2 ≤ 2 * P.length`. | **Lean-checked** | `treeIn_two_calls_mid_bound` |
| 3 | **Asymptotic sharpness of factor 4**: Pairing `treeIn_two_calls_four` with the repo's `GeminiCrossRootLowerBound2Complete.nf_two_calls`, for every `m : ℕ` there exist `P → P' → Q` into `TreeIn Q` with `P.length = 3 * m + 44`, `Q.length = 12 * m + 125`, and `4 * P.length - Q.length = 51`. No bound `Q.length ≤ a * P.length + C` with `a < 4` can hold. | **Lean-checked** | `treeIn_two_calls_four_sharp`, `treeIn_two_calls_not_factor_lt_four` |
| 4 | **Refined two-call constants**: When `P'` is `Linked` (`6 ≤ P'.length`, all rows `≤ 6`), `Q.length + 15 ≤ 4 * P.length`. When `P'` is `FlatTape` and `P.dropLast` is `AstraA2.Stable`, `Q.length + 17 ≤ 4 * P.length`. | **Lean-checked** | `treeIn_two_calls_linked`, `treeIn_two_calls_flat` |
| 5 | **Deletion-step two-call `ThirdOn`**: If `P' = P.dropLast`, `ThirdOn` (`6 + wN eC f.1 + 16 ≤ 3 * P.length`) holds for all `L ≥ 12` (`6 ≤ wN eC f.1`). If `Q = P'.dropLast`, `ThirdOn` holds for all `L ≥ 23` (`17 ≤ wN eC f.1`). | **Lean-checked** | `treeIn_two_calls_del_first_third`, `treeIn_two_calls_del_second_third` |
| 6 | **Self-contained one-call `+ 5` bound**: For every `TreeIn Q`, `Q.length + 5 ≤ 2 * P.length` (reproved against repo-only imports without depending on unfiled inbox modules), plus `Grows` length dichotomy under `dropLast ≤ 6`. | **Lean-checked** | `treeIn_call_five`, `linked_call_five`, `grows_eq_or_add_one_of_dropLast_le_six` |
| 7 | **Correction to `2026-12-24-2100-gemini-third-call-exact.md`**: `Shape.Kd.S` is **not** the only source of 6-entry `Form.upper` rows with `headD 0 ≥ 3` and `step = 3` in the recursive class. `Product.readAt j p k = ([3,4,j,p,k,k+1], 3)` (`BOPathArityPointer.lean:39`) is a second source (used in `arityPair`, `movePosition`, `Src.im4`, `Mixed.rows`). `NoHeadZero` holds for `Pure` and for `Shape.Lawful` tapes with no `.S` row, but fails for `readAt`. | **Lean-checked** | `NoHeadZero.pure`, `noHeadZero_lawful_no_S`, `readAt_high_six` |
| 8 | **`L = 15` one-call barrier theorem**: There exist a valid 10-row tape `l15P` and a 15-row `Shape.Lawful`, `Linked (l15Q.drop 3)`, all-rows-`≤ 6` tape `l15Q` with `M l15P = some l15Q` and `l15Q.length + 5 = 2 * l15P.length` (so `l15Q.length + 6 ≤ 2 * l15P.length` fails). Hence closing the `L = 15` one-call gap for `TreeIn Q` **cannot** be done by row-shape, `Shape.Lawful`, or `Linked` invariants alone—it requires rank or `famF`-reachability input. | **Lean-checked** | `l15_lawful_witness` |
| 9 | **Python enumeration at `L = 15`**: Exhaustive search over `Shape.Lawful` tapes of length 15 with `P.length = 10` (`cutLo r = 2`) found 728 `Shape.Lawful` solutions (including the `Linked` witness `l15Q`). | **Hand proof** (scripted search, not formalized in Lean; the concrete witness `l15Q` itself is Lean-checked) | — |

---

## 2. Plain Statement of Limitations (What Remains Open)

To be completely clear about what is **not** proved here:

1. **Two-call `ThirdOn` (`6 + wN eC f.1 + 16 ≤ 3 * P.length`) at rank `ε_ f.repr` remains open** when neither call is a deletion. The sharp two-call length bound is `Q.length + 9 ≤ 4 * P.length`, which only yields `4 * P.length ≥ L + 9` (not `3 * P.length ≥ L + 16`) purely from `Q.length ≥ 6 + wN eC f.1`. The witness family `nf_two_calls` achieves `Q.length / P.length → 4` precisely because `nfQ m` is **not** minimal-length for its rank (it pads `Q` with non-rank-increasing rows). Proving `ThirdOn` for two (or arbitrary) calls into `TreeIn Q` therefore cannot go through a length-only bound `Q.length ≤ c * P.length`: it must use the rank hypothesis `HasRankRaw P (ε_ f.repr)` to bound how much redundant length `Q` can carry relative to `wN eC f.1`, or work directly on rank-minimal / `famF`-reachable tapes.
2. **The `L = 15` one-call subcase (`wN eC f.1 = 9`, `P.length = 10`, `Q.length = 15`, `cutLo r = 2`) remains open** for `TreeIn Q` at rank `ε_ f.repr`. What is settled is a **structural barrier**: `l15_lawful_witness` proves that no argument using only `Valid P`, `M P = some Q`, `Shape.Lawful Q`, `Linked (Q.drop 3)`, and `∀ z ∈ Q, z.1.length ≤ 6` can rule out `(P.length = 10, Q.length = 15)`. Closing `L = 15` must use either `TreeIn Q` (`famF`-reachability / `decode` structure) or the rank `ε_ f.repr` with `wN eC f.1 = 9`.
3. **Arbitrary call chains (`ThirdJoint`) remain open**, for the same structural reason as (1): iterating `P → P'` without rank control doubles length per call (`2^k`), whereas `ThirdJoint` needs a `k`-independent lower bound `3 * P.length ≥ L + 16` from `HasRankRaw P (ε_ f.repr)`.

---

## 3. Technical Overview of Proofs

### 3.1 `Grows` Dichotomy & Two-Call Bound (`Sections 1–3`)
In a two-call chain `P → P' → Q` with `TreeIn Q`:
1. The second call `P' → Q` into `TreeIn Q` satisfies `Q.length + 5 ≤ 2 * P'.length` (`treeIn_call_five`) and `P'.dropLast <+: Q` (`treeIn_call_dropLast_prefix`).
2. Since every row of `Q` has length `≤ 6` (`treeIn_le_six`), every row of `P'.dropLast` also has length `≤ 6`.
3. For the first call `P → P'`, if `P' = P.dropLast` then `P'.length + 1 = P.length`, immediately giving `Q.length + 7 ≤ 2 * P.length` (and `ThirdOn` for `L ≥ 12`, `treeIn_two_calls_del_first_third`).
4. Otherwise `M P = some P'`, so `Grows (lens P₀) (lens P')` where `P₀ = C ++ I`. Because `(lens P').dropLast` has all entries `≤ 6`, `grows_eq_or_add_one_of_dropLast_le_six` proves that either:
   - `lens P' = lens P₀` (no extra row appended by `Grows`), or
   - `(lens P').length = (lens P₀).length + 1` and `7 ≤ (lens P').getLast!`.
   In both cases, counting occurrences of `3` in `lens P'` (`grows_count_three_le`) forces `I[0].1.length ≠ 3` whenever `I` is non-empty, which yields `2 ≤ cutLo r` (`cutLo_ge_two_of_I0_ne_three`), and therefore `P'.length + 2 ≤ 2 * P.length` (`treeIn_two_calls_mid_bound`).
5. Combining `P'.length + 2 ≤ 2 * P.length` with `Q.length + 5 ≤ 2 * P'.length` gives **`Q.length + 9 ≤ 4 * P.length`** (`treeIn_two_calls_four`).
6. Pairing with `GeminiCrossRootLowerBound2Complete.nf_two_calls` gives `4 * P.length - Q.length = 51` for all `m : ℕ` (`treeIn_two_calls_four_sharp`), proving that factor `4` is asymptotically exact (`treeIn_two_calls_not_factor_lt_four`).

### 3.2 `L = 15` Barrier Witness & `readAt` Correction (`Section 4`)
- **Correction:** `2026-12-24-2100-gemini-third-call-exact.md` noted that `Shape.Kd.S` rows have `headD 0 ≥ 3`. Auditing `BOPathArityPointer.lean:39` shows `Product.readAt j p k = ([3, 4, j, p, k, k + 1], 3)` is a second source of 6-entry `Form.upper` rows with `headD 0 = 3` and `step = 3` (`readAt_high_six`). Meanwhile, `NoHeadZero` (`length = 6 → headD 0 = 0`) holds for all `Pure` tapes (`NoHeadZero.pure`) and all `Shape.Lawful` tapes without `.S` (`noHeadZero_lawful_no_S`).
- **Barrier witness (`l15_lawful_witness`):** Define `l15g : ℕ → Shape.Kd` by:
  - rows `1..2`: `.B`
  - row `3`: `.R`
  - rows `4..9`: `.N 3, .N 4, .N 5, .N 6, .N 7, .N 8`
  - row `10`: `.K 9`, row `11`: `.F 10`
  - rows `12..15`: `.S 10 11, .S 10 12, .S 10 13, .S 10 14`
  Take `l15Q := Shape.tape l15g 15` and `l15P := Shape.tape l15g 9 ++ [([0, 1, 2, 8, 9, 10, 11], 3)]`.
  Lean checks: `Valid l15P`, `Shape.Good l15g 16`, `Linked (l15Q.drop 3)`, `∀ z ∈ l15Q, z.1.length ≤ 6`, `M l15P = some l15Q`, `l15P.length = 10`, `l15Q.length = 15`, and `¬ (l15Q.length + 6 ≤ 2 * l15P.length)`.

---

## 4. Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiCrossRootThirdTwoCalls.lean
```
Exit code: `0` (zero errors, zero warnings). Verbatim output:

```text
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.grows_eq_or_add_one_of_dropLast_le_six' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.grows_length_le_add_one_of_dropLast_le_six' depends on axioms: [propext,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.M_eq_copied_of_le_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.linked_call_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_call_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_mid_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_four_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_not_factor_lt_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_linked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_del_first_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.treeIn_two_calls_del_second_third' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.NoHeadZero.pure' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.readAt_high_six' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.noHeadZero_lawful_no_S' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiCrossRootThirdTwoCalls.l15_lawful_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
