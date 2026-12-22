# W18 — Clean-Room Wilken 2021 §3.2 Final Closure: Full Unconditional Theorem 3.36 (`P ≃ TS` via `tsExt` and `evalO`)

You are executing Round **W18** (of a 20-round cap, `W18`–`W20` on Opus 5.5 high) of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Campaign Goal for `W18`–`W20`:**
- **W18 (this round):** Close **full unconditional Theorem 3.36(1, 2, 3)** — prove `tsExt (evalO s) = s` for every `s ∈ IsExtTS` (which by W17's `thm_3_36_1_of_2`, `thm_3_36_3_mono_of_2`, `thm_3_36_3_cont_of_2` IMMEDIATELY discharges all three parts of **Theorem 3.36** on all of `P ≃ TS`!).
- **W19–W20:** Formalize §3.3 connectivity components (`κ`, `ν`, Def 3.37–3.44, Lemmas 3.45–3.48) and §3.4–3.5 core tracking chains (`TC₁`, `tc`, `pred₁`, `pred₂`) & bridge to `R₂` / `coreBound = oneInf stdΩ`.

## Files NOT to touch
- Do **NOT** edit any W1–W17 files (`Wilken2021Hull` through `Wilken2021TSBijection*.lean`) or `lakefile.toml`.
- Create **ONLY** new modules with prefix `Wilken2021Thm336` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021Thm336.lean` and clean splits `Wilken2021Thm336*.lean`) and `lanes/wilken2021/W18-thm336-final/REPORT.md`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1580–1760 (§3.2: Def 3.27–3.35, Lemmas 3.29, 3.31, 3.32, **Theorem 3.36**, Def 3.37).
2. Prior integrated W15 & W17 Lean files & report (already built in `.lake/build/lib/lean`!):
   - `lanes/wilken2021/W17-thm336-close/REPORT.md` (read carefully — W17 already proved full Lemma 3.22, full Lemma 3.31, Theorem 3.36 on all of `M`, and `thm_3_36_1_of_2`, `thm_3_36_2_iff`, `thm_3_36_3_mono_of_2`, `thm_3_36_3_cont_of_2`!)
   - `lean/LogicUnity/CrossRepo/Wilken2021TSBijection.lean`, `Wilken2021TSBijectionEval.lean`, `Wilken2021TSBijectionHat.lean`, `Wilken2021TSBijectionMono.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Eval.lean`, `Wilken2021EvalSk.lean`, `Wilken2021EvalHat.lean`, `Wilken2021EvalCov.lean`, `Wilken2021EvalMNF.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

Import `LogicUnity.CrossRepo.Wilken2021TSBijection`.

### Core Target: Prove `thm_3_36_2 : ∀ s, IsExtTS s → Acc EvalCall s ∧ tsExt (evalO s) = s`!
(And immediately deduce `thm_3_36_1`, `thm_3_36_3_mono`, `thm_3_36_3_cont` via W17's `thm_3_36_1_of_2`, `thm_3_36_3_mono_of_2`, `thm_3_36_3_cont_of_2`!)

Check the exact proof structure (Wilken line 1729: induction on `s ∈ IsExtTS` along `widthLex_wf` on `lSeq s`, using `eval_accessible`!):

1. **Audit W15's `evalO`, `hOp`, `sk`, `lSeq`, `evalStep` on Cases 3 & 4 (`n₀ > 0`) FIRST!**
   - Read `Wilken2021Eval.lean` and `Wilken2021EvalSk.lean` carefully to verify whether `evalStep` / `hOp` / `sk` / `lSeq` matches Wilken Def 3.33–3.35 on every case (especially:
     - `sk` termination & `sk` output ∈ `TS` with last entry `≥ β`,
     - `hOp` output ∈ `TS` & `lSeq (hOp ...) <lex lSeq s` under `WidthLex`,
     - Def 3.35 Case 2 when `β = β₁ * β'` has `β₁ ≤ αₙ` and `αₙ < β`,
     - Def 3.35 Case 3 when `β₁ ∈ E_{> αₙ}`, `k > 1`, `β₂ ≤ μ_{β₁}`,
     - Def 3.35 Case 4 when `n₀ > 0` and `γ = γ_{n₀, m_{n₀}-1}`!).
   - **Important:** If you find ANY bug or edge-case discrepancy in W15's `evalO` / `hOp` / `sk` / `lSeq` on Case 3 or Case 4 (`n₀ > 0`), do NOT get stuck trying to prove a false statement — document the exact discrepancy honestly in `REPORT.md` and define a corrected `evalOClean` (reusing W15's `MNF`/`mts`/`hatOp`!) and prove **Theorem 3.36(1, 2, 3)** unconditionally for it! If W15's `evalO` is already exact on all cases, prove **Theorem 3.36** directly for `evalO`!

2. **Key `sk` / `mts` / `hOp` inversion lemmas (Wilken [59] §3):**
   - Complete **Lemma 3.32** (`mts` reaches `β ↔ β < hatOp τ α ↔ β = α ∨ (tsBase α β).head! ≤ muBase τ α`).
   - Prove **`sk_mem_TS`** and the **insertion-inverse property of `sk` & `hOp`**:
     - Given `s = α ⌢ β ∈ IsExtTS`, in Case 2 (`β₁ ≤ αₙ`): `ts` of `o(α) · β` = `α ⌢ β` (via MNF multiplication + `tsBase_mul_factor`!).
     - In Case 3 (`β₁ ∈ E_{> αₙ}`, `k > 1`, `β₂ ≤ μ_{β₁}`): `ts` of `o(h_{β₂}(α ⌢ β₁)) · β'` = `α ⌢ β`!
     - In Case 4 with `n₀ > 0`: `ts` of `o(h_{β₁}(α↾_{n₀-1} ⌢ γ)) · β` = `α ⌢ β`!
   - Prove the **`lSeq` strict drop** (`WidthLex (lSeq (evalStep s)) (lSeq s)`) so `Acc EvalCall s` holds for EVERY `s ∈ IsExtTS`!

3. **Close Full Theorem 3.36 (`thm_3_36_full`):**
   - `evalO_acc`: `∀ s, IsExtTS s → Acc EvalCall s`
   - `thm_3_36_2`: `∀ s, IsExtTS s → tsExt (evalO s) = s`
   - `thm_3_36_1`: `∀ α, IsAddPrincipal α → evalO (tsExt α) = α`
   - `thm_3_36_3_mono`: `∀ s t, IsExtTS s → IsExtTS t → (SeqLexLT s t ↔ evalO s < evalO t)`
   - `thm_3_36_3_cont`: continuity of `evalO` in its last component (`r ++ [β]`).
   - **Bonus if turns remain cleanly:** Define **Def 3.37** (`nuTS`, `kappaTS` on `P`) and prove their basic monotonicity / continuity properties from Theorem 3.36!

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on all new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021Thm336
  ```
- Append `#print axioms` for EVERY public theorem and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W18-thm336-final/REPORT.md`.
