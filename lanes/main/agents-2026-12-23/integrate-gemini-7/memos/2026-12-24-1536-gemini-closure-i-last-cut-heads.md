# CLOSURE on I (Row 4, Part 3): Last-Cut Heads, Non-Core Dichotomy, Coherent Late-Signed Ultrafilters, and Step-`b` Localization

- **Date:** 2026-12-24
- **Target:** Row 4 of `lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on I`, `S = K`), Part 3: a last cut `a < S` with `PosCoreI S` (covering both Class I and Class II), plus the open step-`b` localization noted in `lanes/main/agents-2026-12-23/closure-i-head/NOTE.md`.
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureILastCutHeads.lean` (`LogicUnity.CrossRepo.GeminiClosureILastCutHeads`, importing `LogicUnity.CrossRepo.RoadClosureICofinal`, compiled cleanly via `/srv/vault/projects/gemini-mcp/bin/lean -j2`).
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1536-gemini-closure-i-last-cut-heads.md`

---

## Plain-Language Scope & Honesty Statement

**`S = K` (`CLOSURE on I`) itself remains OPEN.** None of the results below prove `stageOneI reg = leastCoreI reg` or eliminate `LastObstruction reg`.

What this deliverable *does* resolve (all **Lean-checked**) are four concrete structural gaps left open by `RoadClosureIHead` (`closure-i-head/NOTE.md`) and `RoadClosureICofinal` (`closure-i-cofinal/NOTE.md`) in the last-cut regime (`LastCut a S` with `PosCoreI S`, including Class II where `stageJump reg ≠ S`):

1. **Non-core rows without `CutLimit` (`noncore_changed_single_high`, `noncore_changed_posNext_two`, `noncore_changed_cofinal_dichotomy`)** — **Lean-checked**.
   In `RoadClosureICofinal`, `changed_gains` and `changed_iff_broken` required `CutLimit S`. Without `CutLimit S` (in particular, at any last cut `LastCut a S`), any `ChangedRow reg F t g xs l` with non-core head `p < S` still collapses to a single high point:
   - `xs = ys ++ [y]` with `ys.head? = some p`, every `x ∈ ys` satisfying `x < posNext p`, `S ≤ y`, and `Fact xs l ↔ Fact (ys ++ [S]) l` (`noncore_changed_single_high`).
   - `posNext (posNext p) = S` (`noncore_changed_posNext_two`).
   - Every changed non-core row falls into an exact direction dichotomy (`noncore_changed_cofinal_dichotomy`):
     - **Gained (broken) branch:** `¬Fact (ys ++ [S]) l`, `Broken reg ys l` (cofinally many copies `ys ++ [z]` below `S` are true, while `ys ++ [S]` is false), and `EscapeAt S p`.
     - **Lost (oscillating) branch:** `Fact (ys ++ [S]) l` and `Oscillates reg ys l` (cofinally many `z < S` have `¬Fact (ys ++ [z]) l`, while `ys ++ [S]` is true). Under `CutLimit S`, the oscillating branch is impossible (`not_oscillates_of_cutLimit`).
   - *Why this matters:* `closure-i-head/NOTE.md` noted that the direction of change under `low g` was unknown in Class I / last cut. This shows that the lost-row branch can only happen via cofinal oscillation `Oscillates reg ys l` of a single-high-point row with `posNext (posNext p) = S` and `ys < posNext p`.

2. **Extending `RoadClosureIHead.core_head_row` from Class I to all last cuts with `PosCoreI S` (`posCore_lastCut_changed_row`, `posCore_lastCut_eq_iff_kept`)** — **Lean-checked**.
   `RoadClosureIHead.core_head_row` proved single-row failure only for Class I (`stageJump reg = S`). Here we extend it to **every** `LastCut a S` with `PosCoreI S` (covering both Class I and Class II):
   - If `S ≠ K`, then for some `F ⊆ [a, ∞)` and `t < S` with `a ≤ t`, every `g` with `Late reg F t g` has a `ChangedRow reg F t g xs l` whose head `p` satisfies `a ≤ p < S` and falls into one of two cases (`posCore_lastCut_changed_row`):
     - **Core-head case:** `PosCoreI p`, so `p = a` (since `LastCut a S` forbids positive cores in `(a, S)`).
     - **Non-core-head case:** `¬PosCoreI p`, `posNext (posNext p) = S`, and `xs = ys ++ [y]` with `ys < posNext p`, `S ≤ y`, and either `Broken reg ys l ∧ EscapeAt S p` or `Oscillates reg ys l`.
   - `posCore_lastCut_eq_iff_kept` gives the exact `S = K` equivalence at any last cut `LastCut a S` with `PosCoreI S`: `S = K` iff for every `F ⊆ [a, ∞)` and `t < S`, some `g` with `Late reg F t g` preserves all `F`-rows with head `a` and all single-high-point non-core rows `ys ++ [y]` with `a ≤ p < S`, `posNext (posNext p) = S`, `ys < posNext p`, `S ≤ y`.

3. **Coherent late-signed ultrafilter characterization of `S = K` (`LateCoherent`, `LimitLate`, `eq_iff_exists_lateCoherent_agrees`, `classI_eq_iff_exists_lateCoherent_agrees`, `lateCoherent_disagrees_of_gap`)** — **Lean-checked**.
   Define `LateCoherent reg V` for an ultrafilter `V : Ultrafilter (Ω → Ω)` to mean `{g | Late reg F t g} ∈ V` for all `F : Finset Ω` and `t < S`, and `LimitLate reg V xs l := ∀ᶠ g in V, Fact (xs.map (low reg g)) l`.
   - Coherent late-signed ultrafilters always exist, with no `PosCoreI S` hypothesis (`lateCoherent_exists`).
   - Every `V` agrees with `Fact` on all wholly-low rows `xs < S` (`limitLate_agrees_low`).
   - Every `LateCoherent` `V` automatically agrees with `Fact` on:
     - all wholly-high rows `xs ≥ S` (`limitLate_agrees_high`),
     - all non-core rows with `posNext (posNext p) < S` (`limitLate_agrees_noncore_low2`), and
     - all non-core rows having at least two points `≥ S` (both `LimitLate` and `Fact` are false, `limitLate_false_noncore_two_high`).
   - For any `PosCoreI S`, `S = K` holds **if and only if** there exists a `LateCoherent reg V` whose `LimitLate reg V` agrees with `Fact` on (i) core-headed rows (`head p < S`, `PosCoreI p`) and (ii) single-high-point non-core rows (`head p < S`, `¬PosCoreI p`, `posNext (posNext p) = S`, `ys < posNext p`, `S ≤ y`) (`eq_iff_exists_lateCoherent_agrees`).
   - In Class I (`stageJump reg = S`), clause (ii) drops out completely: `S = K` iff there exists a `LateCoherent reg V` agreeing with `Fact` on core-headed rows alone (`classI_eq_iff_exists_lateCoherent_agrees`).
   - Conversely, if `S ≠ K` and `CutLimit S`, then **every** `LateCoherent reg V` disagrees with `Fact` on some `Broken` row (`lateCoherent_disagrees_of_gap`).

4. **Step-`b` localization in `LastObstruction` (`SplitRow.mem_b_of_eq_stepUp`, `SplitRow.head_lt_c`, `lastObstruction_step_b_mem_or_limit`)** — **Lean-checked**.
   `closure-i-head/NOTE.md` noted as a hand observation that for `LastObstruction` when `c = stepUp reg b` (`b + 1`), the witnessing `SplitRow` must contain `b` itself. We formalized this cleanly:
   - `SplitRow.mem_b_of_eq_stepUp`: if `SplitRow F b c xs l` and `c = stepUp reg b`, then `b ∈ xs`.
   - `SplitRow.head_lt_c`: every `SplitRow F b c xs l` has a head `p < c`.
   - `lastObstruction_step_b_mem_or_limit`: packages `LastObstruction reg` with `xs.head? = some p`, `a ≤ p < c`, and the branch split: if `up = true` then `c = stepUp reg b ∧ b ∈ xs`; if `up = false` then `a < b ∧ (∀ z, ¬z ⋖ b) ∧ ∃ z ∈ xs, b ≤ z ∧ z < c`.

---

## Claim Grading Summary

| Theorem / Claim | Grade | Scope / Caveat |
|---|---|---|
| `not_oscillates_of_cutLimit` | **Lean-checked** | Requires `CutLimit S` and `p < S` |
| `noncore_changed_single_high` | **Lean-checked** | No `CutLimit` or `PosCoreI S` needed |
| `noncore_changed_posNext_two` | **Lean-checked** | No `CutLimit` or `PosCoreI S` needed |
| `noncore_changed_cofinal_dichotomy` | **Lean-checked** | Covers both gained (`Broken`) and lost (`Oscillates`) branches |
| `posCore_lastCut_changed_row` | **Lean-checked** | Covers all `LastCut a S` with `PosCoreI S` (Class I & II) |
| `posCore_lastCut_eq_iff_kept` | **Lean-checked** | Characterization of `S = K` at a last cut; does not prove `S = K` |
| `lateCoherent_exists` | **Lean-checked** | Unconditional (uses `Classical.choice` via `Ultrafilter.exists_le`) |
| `limitLate_agrees_low` | **Lean-checked** | Holds for all ultrafilters `V` |
| `limitLate_agrees_high` | **Lean-checked** | Holds for all `LateCoherent reg V` |
| `limitLate_agrees_noncore_low2` | **Lean-checked** | Holds for all `LateCoherent reg V` |
| `limitLate_false_noncore_two_high` | **Lean-checked** | Holds for all `LateCoherent reg V` |
| `eq_iff_exists_lateCoherent_agrees` | **Lean-checked** | Exact ultrafilter criterion for `S = K` given `PosCoreI S`; does not prove `S = K` |
| `classI_eq_iff_exists_lateCoherent_agrees` | **Lean-checked** | Core-head-only ultrafilter criterion for Class I (`stageJump reg = S`) |
| `lateCoherent_disagrees_of_gap` | **Lean-checked** | Under `CutLimit S` and `S ≠ K`, every `LateCoherent` ultrafilter fails |
| `SplitRow.mem_b_of_eq_stepUp` | **Lean-checked** | Upgrades hand remark in `closure-i-head/NOTE.md` |
| `SplitRow.head_lt_c` | **Lean-checked** | Purely order-theoretic (`propext`, `Quot.sound` only) |
| `lastObstruction_step_b_mem_or_limit` | **Lean-checked** | Combines `LastObstruction` with `b ∈ xs` in the `up = true` branch |
| `S = K` (`CLOSURE on I`) | **Open** | Remains unproved; next step is ruling out `Broken`/`Oscillates` rows and head-`a` disagreement under `LastCut a S` |

---

## Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureILastCutHeads.lean
```

Output (exit code 0, zero warnings, zero errors):
```text
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.not_oscillates_of_cutLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.noncore_changed_single_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.noncore_changed_posNext_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.noncore_changed_cofinal_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.posCore_lastCut_changed_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.posCore_lastCut_eq_iff_kept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.lateCoherent_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.limitLate_agrees_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.limitLate_agrees_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.limitLate_agrees_noncore_low2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.limitLate_false_noncore_two_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.eq_iff_exists_lateCoherent_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.classI_eq_iff_exists_lateCoherent_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.lateCoherent_disagrees_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.SplitRow.mem_b_of_eq_stepUp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.SplitRow.head_lt_c' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureILastCutHeads.lastObstruction_step_b_mem_or_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
