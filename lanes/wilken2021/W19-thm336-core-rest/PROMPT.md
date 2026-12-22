# W19 — Clean-Room Wilken 2021 §3.2 Final Closure: Discharge `CoreRest` for Full Unconditional Theorem 3.36 (`P ≃ TS`)

You are executing Round **W19** (of a 20-round cap; **W19** and **W20** are the final two rounds, both on Opus 5.5 high) of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Campaign Goal for `W19`–`W20`:**
- **W19 (this round):** Discharge **`CoreRest`** (`Wilken2021Thm336.lean`) to close **full unconditional Theorem 3.36(1, 2, 3)** on ALL of `P ≃ TS` via `thm_3_36_full_of_rest`!
- **W20 (final round):** Formalize §3.3 connectivity components (`κ`, `ν`, Def 3.37–3.44, Lemmas 3.45–3.48) & bridge to `R₂` / `coreBound` (and close any sub-piece if anything remains).

## Files NOT to touch
- Do **NOT** edit any W1–W18 files (`Wilken2021Hull.lean` through `Wilken2021Thm336.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021Thm336Rest` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021Thm336Rest.lean` and clean splits such as `Wilken2021Thm336RestCase3.lean`, `Wilken2021Thm336RestCase4Zero.lean`, `Wilken2021Thm336RestCase4Pos.lean`) and `lanes/wilken2021/W19-thm336-core-rest/REPORT.md`.

## Sources to read first
1. W18 report and exact `CoreRest` interface (already built in `.lake/build/lib/lean`!):
   - `lanes/wilken2021/W18-thm336-final/REPORT.md` (especially lines 56–113!)
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336Core.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336Step.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Thm336Case2.lean` & `Wilken2021Thm336Case2Lift.lean` (reuse `ts_main_branch`, `split_roots`, `case2_join_base`, etc.!)
2. Wilken's two texts (the exact proof of Cases 3 & 4 is in [59] Thm. 3.20!):
   - `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2018-tracking-chains-revisited.txt` — lines 500–620 (Thm. 3.20, esp. lines 546–599 for Cases 3, 4.1, and 4.2, plus Def. 3.10–3.14 and Remark after Def. 3.11).
   - `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1580–1770 (§3.2 Def 3.27–3.35, Lemmas 3.29, 3.31, 3.32, Theorem 3.36, Def 3.37).
3. W15/W16/W17 helpers already built:
   - `lean/LogicUnity/CrossRepo/Wilken2021EvalSk.lean`, `Wilken2021EvalHat.lean`, `Wilken2021EvalCov.lean`, `Wilken2021Eval.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021TSIsoPersist.lean`, `Wilken2021TSBijectionHat.lean`, `Wilken2021TSBijectionEval.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

Import `LogicUnity.CrossRepo.Wilken2021Thm336`.

Recall from `Wilken2021Thm336.lean` that **`lamTS_acc`** (`<lex` well-founded on `λ-TS`), the induction, all shape obligations, and **Case 2** (`core_case2`) are ALREADY proved unconditionally! You do NOT need `lSeq` or `ht` at all. All that remains for **full unconditional Theorem 3.36(1, 2, 3)** is proving:
```lean
theorem core_rest (l : TSOrd) (s : List TSOrd) (hs : IsLamTS l s) : CoreRest l s
```
and plugging it into `thm_3_36_full_of_rest core_rest` to export the unconditional theorems:
- `thm_3_36_full` (all 5 clauses: `Acc EvalCall s`, `tsExt (evalO s) = s`, `evalO (tsExt a) = a`, `SeqLexLT s u ↔ evalO s < evalO u`, and continuity of `evalO` in the last entry)
- Individual named exports `thm_3_36_acc`, `thm_3_36_2`, `thm_3_36_1`, `thm_3_36_3_iff`, `thm_3_36_3_cont`.

Break `core_rest` cleanly into its 3 concrete parts (mirroring Wilken [59] Thm. 3.20 lines 546–599):

1. **Case 3 (`¬ EvalC2 p b`, `EvalC3 p b`):**
   - **TS-membership:** `IsLamTS l (hOp (evalSecond b) p (mnfHead b))` — here `hOp β₂ p β₁ = p ++ sk β₂ β₁`; prove from W15's `skAt` equations that each step of `sk` is `∈ E`, strictly increasing, and obeys truncated `μ ≤ μ`.
   - **Lift:** `∀ x, IsAddPrincipal x → tsExt x = hOp (evalSecond b) p (mnfHead b) → tsExt (x * mnfTail b) = p ++ [b]` — the "`δ_j · β₂ > μ_{δ_{j-1}}`" / `sk`-inversion calculation from [59] Thm. 3.20 Case 3.

2. **Case 4, `n₀ = 0` (`¬ EvalC2 p b`, `¬ EvalC3 p b`, `evalFourth p b = none`):**
   - Every block `γ_i` is a singleton, and we need **`tsExt b = p ++ [b]`**.
   - This is the converse of W17's `tsBase_step_single`: base-change along singleton relative tracking sequences (note the `υ`-root prefix handled cleanly via `split_roots` / `ts_main_branch` from `Wilken2021Thm336Case2Lift`).

3. **Case 4, `n₀ > 0` (`¬ EvalC2 p b`, `¬ EvalC3 p b`, `evalFourth p b = some r`):**
   - **Order drop (`SeqLexLT r (p ++ [b])`):** positional bookkeeping inside `evalBlocks` + W16's `tsBase_bounded` (`γ < α_{n₀}`).
   - **TS-membership (`IsLamTS l r`):** prove `β₁ < hatOp ... γ` (Remark after [59] Def. 3.11) + full Lemma 3.32 (`mts` is a `μ`-covering when `β₁ < γ̂`) + `sk` membership.
   - **Lift (`∀ x, IsAddPrincipal x → tsExt x = r → tsExt (x * b) = p ++ [b]`):** the max-covering / critical-index calculation of [59] Thm. 3.20 Case 4.2.

4. **Bonus if full `thm_3_36_full` closes with turns to spare:**
   - Start §3.3 Def. 3.37 (`nuTS`, `kappaTS` on `P`, `IsKappa`, basic monotonicity/order properties from `thm_3_36_full`) in a separate module `Wilken2021Thm336RestS33.lean` imported by `Wilken2021Thm336Rest.lean`.

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021Thm336Rest
  ```
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY subsets of `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W19-thm336-core-rest/REPORT.md`.
