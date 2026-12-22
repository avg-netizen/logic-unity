# W17 — Clean-Room Wilken 2021 §3.2 Final Closure: Full Lemma 3.22, Lemma 3.31, and Full Theorem 3.36 (`P ≃ TS`)

You are executing Round **W17** (of a 20-round cap, `W17`–`W20` on Opus 5.5 high) of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Campaign Goal for `W17`–`W20`:** Close **Theorem 3.36** in `W17`, then use `W18`–`W20` for §3.3–3.6 core tracking chains and §4 core realization toward **Milestone 1 (`coreBound = oneInf stdΩ` and `unmarkedOrderType = coreBound`)**.

## Files NOT to touch
- Do **NOT** edit any W1–W16 files (`Wilken2021Hull` through `Wilken2021TSIso*.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021TSBijection` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021TSBijection.lean`, and clean splits like `Wilken2021TSBijectionMono.lean`, `Wilken2021TSBijectionHat.lean`, `Wilken2021TSBijectionMain.lean`) and `lanes/wilken2021/W17-thm336-close/REPORT.md`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1510–1760 (§3.2: Lemma 3.22, Def 3.28–3.35, Lemmas 3.29, 3.31, 3.32, **Theorem 3.36**, Def 3.37).
2. Prior integrated W15–W16 Lean files & report (already compiled in `.lake/build/lib/lean`!):
   - `lanes/wilken2021/W16-thm336/REPORT.md` (read carefully — it spells out the EXACT three remaining pieces for Lemma 3.22, Lemma 3.31, and Theorem 3.36!)
   - `lean/LogicUnity/CrossRepo/Wilken2021TSIso.lean`, `Wilken2021TSIsoMono.lean`, `Wilken2021TSIsoPersist.lean`, `Wilken2021TSIsoSeg.lean`, `Wilken2021TSIsoSound.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Eval.lean`, `Wilken2021EvalSk.lean`, `Wilken2021EvalHat.lean`, `Wilken2021EvalCov.lean`, `Wilken2021EvalMNF.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

Import `LogicUnity.CrossRepo.Wilken2021TSIso`.

1. **Full Lemma 3.22 (`lemma_3_22_full` & unconditional `tsExt_strictMono`):**
   - Close the single remaining case (`γ ∉ M, γ > τ^ω`) of `BaseLexMono (fun _ => True)`!
   - Key insight for W16's open Sub-case 2.2 (when `α ∈ (γ̄, γ)` and `ts(γ)` retreats to index `i₀`):
     - Write `γ = γ̄ · β` (`β ∈ M_{>1}`), and `α = γ̄ · δ` with `1 < δ < β`.
     - Compare `ts(α)` and `ts(γ)` by **induction on the number of MNF factors of `δ`** (with `γ̄` fixed, just as Wilken says on line 1520: "induction along the inductive definition of `ts_τ(γ)` with a subsidiary induction along the inductive definition of `ts_τ(α)`")!
     - When `δ = β₁ · … · β_k` with `β₁ ≥ … ≥ β_k` in `M`, note `β₁ < β` (since `δ < β` and `β ∈ M` is multiplicatively principal!!).
     - Wait — look how CLEAN that makes it!! Because `β ∈ M`, `δ < β` implies EVERY MNF factor `β_r` of `δ` is `< β`, and in fact `β₁ < β`!
     - Now trace `ts(γ̄)` = `(α₁, …, αₙ)` as you insert `β₁` (forming `γ̄ · β₁`), then `β₂`, …, then `β_k`, vs inserting `β` (forming `γ̄ · β`):
       - When inserting `β` into `(α₁, …, αₙ)`, the insertion index is `i₀ = max ({1} ∪ {j ∈ {2, …, n} | cand_head(α_j, β) ≤ μ_{α_{j-1}}})`.
       - When inserting `β₁ < β`: compare `cand(α_j, β₁)` vs `cand(α_j, β)`!
         - Since `β₁ < β` and BOTH are in `M`, we ALREADY HAVE **W16's `lemma_3_22_mult`** (`ts_{α_j}(β₁) <lex ts_{α_j}(β)`)!!
         - In particular, `cand_head(α_j, β₁) ≤ cand_head(α_j, β)` for EVERY `j`!
         - Therefore `i₀(β₁) ≥ i₀(β)`!!
         - **WAIT A SECOND!! STOP AND CHECK THAT!!**
           - If `i₀(β₁) > i₀(β)`: then `ts(γ̄ · β₁)` keeps `α_{i₀(β)}` at position `i₀(β)`, whereas `ts(γ̄ · β)` replaces `α_{i₀(β)}` with `cand_head(α_{i₀(β)}, β) > α_{i₀(β)}` (strictly larger!! Wait: if `β ≤ α_{i₀}`, `α_{i₀} · β > α_{i₀}`; if `β > α_{i₀}`, every entry of `ts_{α_{i₀}}(β)` is `> α_{i₀}`!!)!
           - So `ts(γ̄ · β₁)` ALREADY drops strictly below `ts(γ̄ · β)` AT POSITION `i₀(β)` — AND EVERY SUBSEQUENT INSERTION `β₂ ≤ β₁ < β`, …, `β_k` HAS `i₀ ≥ i₀(β)` (or stays strictly `< cand_head(α_{i₀(β)}, β)` at position `i₀(β)` by `tsInsertRev_persist`!)!
           - And if `i₀(β₁) = i₀(β)`: then at position `i₀(β)`, `ts(γ̄ · β₁)` replaces `(α_{i₀}, …)` with `cand(α_{i₀}, β₁) <lex cand(α_{i₀}, β)` (strictly `<lex` by W16's `lemma_3_22_mult`!), and subsequent factors `β₂, …, β_k ≤ β₁` only grow below `β` (`α_{i₀} · δ < α_{i₀} · β` when `β ≤ α_{i₀}`, or by induction on `ts_{α_{i₀}}(δ)` when `β > α_{i₀}`!)!
     - **THAT'S THE EXACT MISSING INVARIANT!!** Check it in Lean and plug into W16's `tsExt_strictMono_lex` to get **unconditional `lemma_3_22_full` and `tsExt_strictMono`**!!

2. **Lemma 3.31 (`lemma_3_31`):**
   - For `τ ∈ E₁`, `α ∈ (τ, infOp τ) ∩ E`:
     1. `∀ β ∈ (α, muBase τ α] ∩ E`, `hatOp α β ≤ hatOp τ α`,
     2. `lambdaOp (baseΩ τ) (baseΩ α) α < hatOp τ α`.

3. **Full Theorem 3.36 (`thm_3_36_1`, `thm_3_36_2`, `thm_3_36_3`):**
   - First check `evalO` (from `Wilken2021Eval`) on the `sk`/`mts`/`hOp` paths (Cases 3 & 4 with `n₀ > 0`), and prove:
     - **Key `hOp`/`sk`/`mts` lemmas**: `sk` properties (`sk β γ ∈ TS`, termination, last entry `≥ β`, `o(hOp ...)` inverse with `tsBase` insertion!).
     - **`thm_3_36_1` (`evalO_tsExt`)**: for every `α ∈ P` (priority #1: every `α ∈ P ∩ [1, oneInf stdΩ]`, ideally ALL `α ∈ P`!), **`evalO (tsExt α) = α`**!
     - **`thm_3_36_2` (`tsExt_evalO`)**: for every `s ∈ IsTS 1` (and ideally every `s ∈ IsExtTS`), **`tsExt (evalO s) = s`**!
     - **`thm_3_36_3`**: plug into W16's `evalO_strictMono_of` & `evalO_continuous_of` to get **unconditional strict lex-monotonicity and last-component continuity of `evalO`**!!
   - *(Note on `Core(R₂)` priority: if generalizing `thm_3_36_1`/`thm_3_36_2` across arbitrary `υ`-segments hits any snag, prove it unconditionally on ALL of `P ∩ [1, oneInf stdΩ]` / `IsTS 1` FIRST so Milestone 1 (`W18`–`W20`) is 100% unblocked, and lift to all of `P` / `IsExtTS` right after!)*

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021TSBijection
  ```
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W17-thm336-close/REPORT.md`.
