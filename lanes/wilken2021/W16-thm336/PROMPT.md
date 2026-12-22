# W16 — Clean-Room Wilken 2021 §3.2 Closure: Full Lemma 3.21, Lemma 3.22, and Theorem 3.36 (`P ≃ TS` Order Isomorphism via `ts` and `evalO`)

You are executing Round **W16** (of a 20-round cap, `W16`–`W20` on Opus 5.5 high) of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Campaign Goal for `W16`–`W20`:** Land **Milestone 1** unconditionally in Lean: **`coreBound = oneInf stdΩ`** and **`unmarkedOrderType = coreBound`** (Wilken 2021 Theorem 4.2 on `[0, 1^∞]` / Carlson–Wilken Thm 7.9).
Your job in **W16** is to completely close **§3.2 (`Theorem 3.36`)** — the exact order-isomorphism between additive principal ordinals and tracking sequences (`o(ts(α)) = α`, `ts(o(s)) = s`, `o` strictly lex-increasing and continuous in its last component), at least on the full core segment `[1, oneInf stdΩ]` (and on all of `P` / `TS` wherever it comes directly from `tsExt`/`evalO`!).

## Files NOT to touch
- Do **NOT** edit any W1–W15 files (`Wilken2021Hull` through `Wilken2021Eval*.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021TSIso` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021TSIso.lean`, and clean splits like `Wilken2021TSIsoSound.lean`, `Wilken2021TSIsoMono.lean`, `Wilken2021TSIsoMain.lean`) and `lanes/wilken2021/W16-thm336/REPORT.md`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1450–1735 (§3.2: Def 3.19–3.35, Lemmas 3.21, 3.22, 3.29, 3.31, 3.32, **Theorem 3.36**).
2. Prior integrated W12–W15 Lean modules & reports (already built in `.lake/build/lib/lean`!):
   - `lanes/openai/W14-ts-sound/REPORT.md` (gives the exact ~40-line recipe to finish `lemma_3_21_full` / `tsBase_mem_TS` / `tsExt_mem_ExtTS` using `Wilken2021TSFullSound`'s `doInsert`!)
   - `lean/LogicUnity/CrossRepo/Wilken2021TSFull.lean`, `Wilken2021TSFullSplit.lean`, `Wilken2021TSFullSound.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021EvalMNF.lean`, `Wilken2021EvalCov.lean`, `Wilken2021EvalHat.lean`, `Wilken2021EvalSk.lean`, `Wilken2021Eval.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021MuBase.lean` (`lemma_3_10`, `muOp_raise_mem`).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

Import `LogicUnity.CrossRepo.Wilken2021TSFullSound` and `LogicUnity.CrossRepo.Wilken2021Eval` (and `Wilken2021MuBase`).

1. **Close Full Lemma 3.21 (`tsBase_mem_TS` & `tsExt_mem_ExtTS`):**
   - Finish W14's outer strong induction (note `Wilken2021TSFullSound` has `private doInsert`, so either re-expose cleanly or write the direct ~80-line strong induction in `Wilken2021TSIsoSound.lean` importing `Wilken2021TSFull` + `Wilken2021TSFullSplit` + `Wilken2021EvalMNF`!) to prove:
     - `tsBase_mem_TS`: `∀ τ α, IsE1 τ → IsAddPrincipal α → τ ≤ α → α < infOp τ → IsTS τ (tsBase τ α)`
     - `lemma_3_21_full`: all four properties of Lemma 3.21 (1: `α ∈ M`, 2: MNF last factor, 3: strictly increasing epsilon prefix in `(τ, α)`, 4: `μ`-bound + localization subsequence whenever `α_i < α_{i+1}`)
     - `tsExt_mem_ExtTS`: `∀ α, IsAddPrincipal α → IsExtTS (tsExt α)` (using W12's `tsExt_mem_of_base`!).

2. **Lemma 3.22 (`tsBase_strictMono_lex` & `tsExt_strictMono_lex`):**
   - For `τ ∈ E₁` and `α, γ ∈ [τ, infOp τ) ∩ P` with `α < γ`:
     **`SeqLexLT (tsBase τ α) (tsBase τ γ)`**!
   - Deduce **`tsExt_strictMono_lex`**: for `α, γ ∈ P` with `α < γ`, `SeqLexLT (tsExt α) (tsExt γ)` (using `upsilonSeg_mono`!).
   - *(Note: Watch carefully for Lemma 3.31 `λ^τ_α < α̂` and `β̂ ≤ α̂` if needed — prove `lemma_3_31` cleanly here if `W15` left it out!)*

3. **Theorem 3.36 (`P ≃ TS` Order Isomorphism via `ts` and `evalO`):**
   - First check `Wilken2021Eval.lean`'s exact definition of `evalO` (`o`) carefully! Verify that `evalO` matches Wilken Def 3.35 on every case of `TS_1` (i.e., `0-TS` below `oneInf stdΩ`, AND `IsExtTS` on all of `Ord`). If there is any minor mismatch or missing edge case in `evalO` (for example on `tsBase 1` vs `tsExt`, or on `truncMNF` in `sk`), document it honestly and either fix/adapt via a clean wrapper `evalO'` or prove directly on `evalO`!
   - Prove the three parts of **Theorem 3.36**:
     1. **`evalO_tsExt` (Thm 3.36(1))**: for every `α ∈ P` (at minimum every `α ∈ P ∩ [1, oneInf stdΩ]`, ideally all `α ∈ P`), **`evalO (tsExt α) = α`** (and `evalO (tsBase 1 α) = α` for `α ∈ P ∩ [1, oneInf stdΩ)`!).
     2. **`tsExt_evalO` (Thm 3.36(2))**: for every `s ∈ IsTS 1` (and ideally every `s ∈ IsExtTS`), **`tsExt (evalO s) = s`** (proved by induction on `lSeq` along `widthLex_wf`!).
     3. **`evalO_strictMono_lex` & `evalO_continuous_last` (Thm 3.36(3))**:
        - `evalO` is strictly increasing with respect to `SeqLexLT` on `TS` (follows immediately from (1)+(2)+Lemma 3.22 + `SeqLexLT.trichotomy`!!),
        - `evalO` is continuous in its last component (`r ++ [β]` for limit `β ∈ P ∩ (1, μ]` gives `evalO (r ++ [β]) = ⨆ γ < β, evalO (r ++ [γ])` — note that for any `s ∈ TS`, any `δ < evalO (r ++ [β])` in `P` has `tsExt δ <lex r ++ [β]`, and if `evalO r < δ` then `tsExt δ` starts with `r` and has next entry `< β`! That's a gorgeous 15-line proof from (1)+(2)+(3)!).
   - **Bonus if turns permit:** Start Def 3.37 (`kappaTS`, `nuTS` on `Core(R₂)` below `1^∞`) so `W17` can jump straight into `TC` and `pred₁`/`pred₂`!

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021TSIso
  ```
  (and any `Wilken2021TSIso*.lean` sub-modules).
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W16-thm336/REPORT.md`.
