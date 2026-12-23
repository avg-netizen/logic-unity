# RANK (W): Arbitrary-width `NodeFree` finiteness collapse and exact isolated-shell width calibration

- **Date**: 2026-12-23 00:40 CST
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-0001-gemini-rank-isolated-width-collapse.md`
- **Target**: Active 2 — RANK `(W)` (components 4, 6, 8)
- **Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankIsolatedWidthCollapse.lean` (`LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse`)
- **Build check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankIsolatedWidthCollapse.lean` — exited with `EXIT=0`, zero errors, zero warnings, no `sorry`, no `native_decide`, standard axioms only.

---

## Summary of Results

All claims below are **Lean-checked** in `LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse` (with the width-5 trichotomy combining our `isoSup_five` with existing repo theorems `RankWidth.below_six` and `RankWidth.width_five_lower`).

### 1. Arbitrary-width `NodeFree` and `HighOnly` collapse laws (unconditional, no `Stable`, no width bound)

Define on suffix rows after `base = [([0,1,2], 1), ([0,1,2,3], 1)]`:
- `HighOrRoot r := High r.1 ∨ ∃ z : Row, z.length = 2 ∧ High z ∧ r = ([0, 1, 2] ++ z, 2)`
- `NodeFree D := ∀ r ∈ D, HighOrRoot r`
- `HighOnly D := ∀ r ∈ D, High r.1`

Even when rows in `D` have **arbitrary length**, `base ++ D` is **not assumed `Stable`**, and `M` fires **active non-trivial `fullcomp` completions**:
- **`M_nodeFree` / `fullcomp_nodeFree` / `copiedBody_nodeFree`** *(Lean-checked)*: `NodeFree` is preserved by `.del`, `.succ`, `copied`, `fullcomp`, `finish _ (schedule _)`, and `M`.
- **`nodeFree_ne_limit`** *(Lean-checked)*: `NodeFree D` implies `Raw.case (base ++ D) ≠ .limit`.
- **`nodeFree_rank_lt_omega`** *(Lean-checked)*: For every valid tape `base ++ D` with `NodeFree D` and every ordinal `a`, `HasRankRaw (base ++ D) a → a < ω`.
- **`highOnly_rank_eq_zero`** *(Lean-checked)*: `HighOnly D` is preserved by `.del` and `M`, forbids both `.successor` and `.limit`, and forces `HasRankRaw (base ++ D) a → a = 0`.

### 2. Exact isolated-shell width calibration (`isoSup n`, unconditional in ZFC)

Recall `ClaudeRank2Sum.isoRanks n` (ranks of valid stable tapes `base ++ D` with `Isolated D` and row lengths `≤ n`) and `isoSup n = sSup (isoRanks n)`:
- **`isoSup_le_four`** *(Lean-checked)*: For every `n ≤ 4`, `isoSup n = 0` (every isolated suffix of width `≤ 4` is `HighOnly`).
- **`isoSup_five`** *(Lean-checked)*: **`isoSup 5 = ω`** (exact equality, unconditional in ZFC).
  - Upper bound: `NodeFree.of_isolated_width5` shows every `Isolated D` of width `≤ 5` is `NodeFree`, so every `a ∈ isoRanks 5` satisfies `a < ω`.
  - Lower bound (`natCast_mem_isoRanks_five`): repeating `Above.leaf` `k` times via `RawIsolatedProduct.repeated_isolated` yields `(k : O) ∈ isoRanks 5` for every `k : ℕ`.
- **Width-5 trichotomy** *(Lean-checked across this file + repo `RankWidthFive`/`RankWidthSeed`)*:
  `1 = linkedSup 5 < ω = isoSup 5 < ε₀ ≤ narrowSup 5`.
- **`width_five_infinite_needs_seam_crossing`** *(Lean-checked)*: Every valid width-5 tape `base ++ D` of infinite rank (`ω ≤ a`) must violate `Isolated D`, i.e., must contain a seam-crossing row `s ∈ D` with `¬ Shell s` (such as `([2,3,4,5,6], 2)` in `RankWidthSeed.seed` or `([2,3,4,5], 1)` in `Stages.startTape k`).

### 3. Width `n ≥ 6` isolated-shell and narrow closure laws

- **`isoRanks_mul_omega` & `isoSup_mul_omega`** *(Lean-checked, unconditional in ZFC)*: For every `n ≥ 6`, `isoRanks n` is closed under `a ↦ a * ω` for `0 < a` (via `RawIsolatedProduct.omegaPointer`, which appends `nodeRow 3 _` of length `6 ≤ n` and preserves `Isolated`), and `x < isoSup n → x * ω < isoSup n`.
- **`top_le_isoSup_six` & `omega0_lt_isoSup_six`** *(Lean-checked, unconditional in ZFC)*: `nextOf (top (fun a => ε_ a)) coreBound ≤ isoSup 6` (and hence `ω < isoSup 6`), showing the sharp jump of `isoSup n` across `n = 4 → 5 → 6`: `0 → ω → ≥ top ε`.
- **`isoSup_eq_narrowSup` & `narrowSup_mul_omega`** *(Lean-checked, conditional on `LinkedRankedAt n`)*: For `n ≥ 6`, under `LinkedRankedAt n`, `isoSup n = narrowSup n` and `x < narrowSup n → x * ω < narrowSup n` (extending `ClaudeRank2Sum.narrow_principal` from `+` to `· * ω`).

---

## Scope & Limitations (Plain Statement)

- **Does not decide `(W)`**: `Reaches n` remains open. These results calibrate the isolated-shell subhierarchy `isoSup n` completely at `n ≤ 5` (`0` for `n ≤ 4`, `ω` for `n = 5`) and establish structural closure/obstruction laws, not an upper bound on `narrowSup 5` or `narrowSup 6`.
- **Conditionality at `n ≥ 6`**: `isoSup_mul_omega`, `top_le_isoSup_six`, and `omega0_lt_isoSup_six` are completely unconditional in ZFC. By contrast, `isoSup_eq_narrowSup` and `narrowSup_mul_omega` are conditional on `ClaudeRank2Sum.LinkedRankedAt n` (rank existence for linked tapes of width `≤ n`), matching the hypothesis of `ClaudeRank2Sum.narrow_principal`.
- **Structural takeaway for width 5**: `isoSup 5 = ω` explains why `ClaudeRank2Sum`'s `lam`-based isolation trick cannot establish additive principality of `narrowSup 5` via `Isolated` tapes: any width-5 tape reaching rank `≥ ω` must cross the seam (`¬ Shell`).

---

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.nodeFree_rank_lt_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.highOnly_rank_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.width_five_infinite_needs_seam_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.top_le_isoSup_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.omega0_lt_isoSup_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.isoSup_eq_narrowSup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankIsolatedWidthCollapse.narrowSup_mul_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
