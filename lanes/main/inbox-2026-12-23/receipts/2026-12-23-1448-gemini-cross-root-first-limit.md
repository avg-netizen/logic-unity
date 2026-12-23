# CROSS-ROOT: The First Limit Tape of a Tape Over a Block (BLOCKED-OPUS56 #16)

- **Date:** 2026-12-23 (14:48–15:02 CST)
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1448-gemini-cross-root-first-limit.md`
- **Target:** Item #16 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (building on commit `8942db7` / `lanes/main/agents-2026-12-23/rule-five/NOTE.md` and `RoadCrossRootOpsCountFive.lean`).
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiFirstLimitBlock.lean` (module `LogicUnity.CrossRepo.GeminiFirstLimitBlock`, compiles cleanly against `LogicUnity.CrossRepo.RoadCrossRootOpsClass` with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `RC=0`, zero warnings, zero `sorry`, zero `native_decide`).

---

## Executive Summary

For a valid tape over a block `stem ++ U` (`Block U x`, `U ≠ []`), running **rule 5 (`M`) without rule 4** always terminates in finitely many deterministic steps at a unique first non-`M` tape `stem ++ L` of the same rank `x` (`Block L x`), where `Raw.case (stem ++ L) ∈ {.limit, .del}` (never `.zero` or `.successor`).

The four sub-questions of item #16 resolve as follows:

1. **How many calls and rows does this take?**
   - **Row monotonicity (Lean-checked):** Every valid rule-5 step is non-shrinking (`P.length ≤ Q.length`, `m_length_le`) and preserves `P.dropLast` as a prefix of `Q.dropLast` (`m_dropLast_prefix`). The lower bound of `0` added rows is **tight** even on an assembled block: `readyIter 1 atomRows` takes `1` rule-5 call and adds `0` rows (`2 → 2`, `zero_added_rows_witness`).
   - **Exact formulas on layers and iterated diagonal stubs (Lean-checked):**
     - `layer p A B` (with `B ≠ []`) has the **exact same** rule-5 call count `k` and added rows `B'.length - B.length` as `B` alone (`firstLimit_layer`, `layer_added_rows`).
     - `Calc.ready U` calls for rule 5, steps in 1 call to `layer 1 U U`, and reaches `layer 1 U U'` in `k + 1` calls when `U` reaches `U'` in `k` calls (`firstLimit_ready`).
     - Iterated stubs `readyIter n U := Calc.ready^[n] U` (for `LE U`, `U ≠ []`) have block length `U.length + n`, take **exactly `n` rule-5 calls** (`firstLimit_readyIter`), and land on `readyLimit n U` of length `(n + 1) * U.length + n * (n - 1) / 2` — adding `n * (U.length - 1) + n * (n - 1) / 2` rows (**quadratic** in `n` from a linear-size input block).
   - **No universal bound from rank alone (Lean-checked):** For every `n : ℕ`, there are assembled blocks `U₁ = readyIter n atom2` and `U₂ = readyLimit n atom2` of the same rank `selfPow n (ω ^ ω)` taking `n` vs `0` calls and adding `n + n * (n - 1) / 2` vs `0` rows (`call_count_not_rank_invariant`).

2. **Does it depend on the description only?**
   - **No — neither on the rank nor on the `OrdP` normal-term description `leafP` (Lean-checked):** Two assembled blocks of the same rank always receive the exact same `OrdP` leaf term `t : Te Ix` (`assembled_same_rank_same_leafP`), yet `U₁ = readyIter n atom2` and `U₂ = readyLimit n atom2` (both in `Assembled`, `OrdZ`, `OrdP`, with the exact same `leafP` term) take `n` vs `0` calls and add `n + n * (n - 1) / 2` vs `0` rows (`call_count_not_rank_invariant`). Even when both tapes actively call for rule 5 (`Raw.case = .M`), `readyIter 2 atom2` and `layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)` share the same rank `selfPow 2 (ω ^ ω)` and the same `leafP` term, yet take `2` vs `1` calls and land on distinct limit tapes of block lengths `7` vs `8` (`same_rank_diff_firstLimit`).
   - **Also no on `Tr`/`Desc` tree descriptions (hand proof from repo `RoadCrossRootOpsCountFive.lean`):** In `RoadCrossRootOpsCountFive.lean`, the constructor `Tr.five` preserves the tree description `Desc` while changing the realized tape from `U` to its rule-5 successor `Q`; thus a single `Desc` can be realized by both an `M`-calling tape (≥ 1 call) and its first limit tape (0 calls). (Not directly imported into the Lean deliverable because `RoadCrossRootOpsCountMap.olean` is absent from the host build; see Limitations below.)

3. **When do two tapes of one rank reach the same limit tape?**
   - **Exact characterization (Lean-checked):** Two ranked tapes `P, Q` reach the same first limit tape if and only if they are **joinable under `MRun`** (`∃ R k₁ k₂, MRun k₁ P R ∧ MRun k₂ Q R`, `same_firstLimit_iff_joinable`). Because `M` is deterministic, `MRun` induces a forest of finite directed paths terminating at non-`M` tapes; two tapes have the same first limit tape iff they lie in the same connected component (tree) of this rule-5 reduction graph.
   - **Structural prefix obstruction (Lean-checked):** If two nonempty blocks `U, V` reach the same first limit tape `L`, their `dropLast` prefixes must be **prefix-comparable**: `U.dropLast <+: V.dropLast ∨ V.dropLast <+: U.dropLast` (`same_firstLimit_prefix_comparable`).
   - **Explicit failure for equal-rank tapes (Lean-checked):** Equal rank (even with identical `leafP` term, membership in `Assembled`/`OrdZ`/`OrdP`, and both tapes calling for rule 5) is **not** sufficient: `U₁ = readyIter 2 atom2` (limit block length 7) and `U₂ = layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)` (limit block length 8) have rank `selfPow 2 (ω ^ ω)` and reach distinct first limit tapes (`same_rank_diff_firstLimit`).

4. **What does it give as a normal form and as a test for equal ranks?**
   - **Normal form (Lean-checked):** The computable fuel-bounded evaluator `firstLimitFuel : ℕ → Pat → Option Pat` is sound (`firstLimitFuel_sound`) and complete on every ranked tape (`firstLimitFuel_complete`), and the resulting first limit tape is unique (`firstLimit_unique`), idempotent (`firstLimit_idempotent`), and invariant under rule-5 steps (`firstLimit_m_step`). It is therefore a **canonical normal form for rule-5 equivalence (`M`-joinability)** — *not* a canonical normal form for ordinal rank.
   - **Equal-rank test (Lean-checked):** Comparing first limit tapes (`eqByFirstLimit n P Q : Bool`) is **sound** (`eqByFirstLimit_sound`: returning `true` guarantees equal rank) and **strictly incomplete** (`eqByFirstLimit_incomplete`: there exist assembled blocks `U₁, U₂` of the same rank and same `leafP` term for which `eqByFirstLimit n (stem ++ U₁) (stem ++ U₂) = false` for every fuel `n`).

---

## Claim-by-Claim Grading Table

| Claim | Grade | Lean theorem / Evidence |
|---|---|---|
| `FirstLimit P L k` is unique, idempotent, and invariant under a single `M`-step | **Lean-checked** | `firstLimit_unique`, `firstLimit_idempotent`, `firstLimit_m_step` |
| Every ranked tape reaches a unique first non-`M` tape in finitely many rule-5 steps, preserving rank and `Unary` reachability | **Lean-checked** | `firstLimit_exists`, `mrun_rank`, `mrun_unary`, `mrun_reaches` |
| Every valid `M`-step satisfies `P.length ≤ Q.length` | **Lean-checked** | `m_length_le` |
| Every valid stable `M`-step satisfies `P.dropLast <+: Q.dropLast` | **Lean-checked** | `m_dropLast_prefix` |
| Nonempty block tapes satisfy `Raw.case (stem ++ U) ∈ {.limit, .M, .del}` (never `.zero` or `.successor`) | **Lean-checked** | `block_case_trichotomy` |
| `MRun` preserves `Block U x`, non-emptiness, length monotonicity, and `dropLast` prefix persistence | **Lean-checked** | `block_m_step`, `block_mrun` |
| `layer p A B` (`B ≠ []`) has the exact same rule-5 call count and added rows as `B` | **Lean-checked** | `layer_case_eq`, `layer_m_step`, `firstLimit_layer`, `layer_added_rows` |
| `readyIter n U` (`LE U`, `U ≠ []`) takes exactly `n` rule-5 calls and lands on `readyLimit n U` of length `(n + 1) * U.length + n * (n - 1) / 2` | **Lean-checked** | `firstLimit_ready`, `firstLimit_readyIter`, `readyLimit_length`, `readyIter_added_rows` |
| A rule-5 step on an assembled block can add `0` rows (`m_length_le` is tight) | **Lean-checked** | `zero_added_rows_witness` (`readyIter 1 atomRows`, length `2 → 2`) |
| Call count and added rows are not determined by rank or `leafP` normal term (`n` vs `0` calls at the same rank and `leafP` term) | **Lean-checked** | `assembled_same_rank_same_leafP`, `call_count_not_rank_invariant` |
| Call count and added rows are not determined by `Tr`/`Desc` tree descriptions either | **Hand proof** | `RoadCrossRootOpsCountFive.lean` (`Tr.five` preserves `Desc` while advancing one rule-5 step) |
| Two ranked tapes reach the same first limit tape iff they are joinable under `MRun` | **Lean-checked** | `same_firstLimit_iff_joinable` |
| Necessary prefix condition: nonempty blocks reaching the same limit tape have prefix-comparable `dropLast`s | **Lean-checked** | `same_firstLimit_prefix_comparable` |
| Two assembled blocks of the same rank and `leafP` term (both in `OrdZ`/`OrdP`, both calling for rule 5) can reach distinct first limit tapes | **Lean-checked** | `same_rank_diff_firstLimit` (`readyIter 2 atom2` vs `layer 1 (layer 1 atom2 atom2) (readyIter 1 atom2)`) |
| `firstLimitFuel` computes the rule-5 normal form soundly and completely on ranked tapes | **Lean-checked** | `firstLimitFuel_sound`, `firstLimitFuel_of_firstLimit`, `firstLimitFuel_complete` |
| `eqByFirstLimit` is a sound but incomplete equal-rank test | **Lean-checked** | `eqByFirstLimit_sound`, `eqByFirstLimit_incomplete` |

---

## Plain Statement of Limitations & Build Notes

1. **Why `RoadCrossRootOpsClass` was imported instead of `RoadCrossRootOpsCountFive`:**
   On the host build, `/srv/vault/projects/logic-unity/lean/.lake/build/lib/lean/LogicUnity/CrossRepo/RoadCrossRootOpsCountMap.olean` is not compiled, which prevents importing `RoadCrossRootOpsCountClosed` or `RoadCrossRootOpsCountFive` directly without editing/rebuilding the repo. `LogicUnity.CrossRepo.RoadCrossRootOpsClass` compiles cleanly as-is and provides `OrdZ`, `OrdP`, `Assembled`, `Block`, `layer`, `Calc.ready`, `atomRows`, `atom_block`, `leafP`, `leafP_sound`, `leafP_iff`, and `RawStablePrefixAccess.M_keeps_stable_prefix`. Consequently, the non-dependence on `leafP` (the `OrdP` normal-term description) is **Lean-checked**, while the analogous observation for `Tr`/`Desc` via `Tr.five` in `RoadCrossRootOpsCountFive.lean` is stated as a **hand proof**.
2. **Scope of the normal form:**
   `firstLimitFuel` is a canonical normal form **only** modulo rule-5 (`M`) reduction — not modulo ordinal rank equality. Because `M` never shrinks a tape and never rewrites `P.dropLast`, two distinct limit blocks of the same rank (or even two `M`-calling blocks of the same rank with incompatible `dropLast` prefixes, as in `same_rank_diff_firstLimit`) are permanently separated under rule 5 alone.
3. **Rule-5 termination case:**
   On a nonempty block tape `stem ++ U`, `Raw.case` at the first non-`M` tape can be `.limit` or `.del` (`block_case_trichotomy`). For `LE` blocks (ending in a `nodeRow`, i.e., `k = 0`) and for `readyLimit n U` (when `LE U`), the terminal case is specifically `.limit` (`le_case_limit`).

---

## Verification & `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiFirstLimitBlock.lean
```
Exit code: `RC=0` (zero errors, zero warnings; `grep -n "sorry\|native_decide"` returned empty).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_unique' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_idempotent' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_m_step' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.m_length_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.m_dropLast_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.block_case_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.block_mrun' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimit_readyIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.zero_added_rows_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.call_count_not_rank_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_firstLimit_iff_joinable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_firstLimit_prefix_comparable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.same_rank_diff_firstLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimitFuel_sound' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.firstLimitFuel_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.eqByFirstLimit_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiFirstLimitBlock.eqByFirstLimit_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
