# W14 — Clean-Room Wilken 2021 §3.2 Soundness Closure: Full Lemma 3.21(2–4), `tsBase_mem_TS`, `tsExt_mem_ExtTS`, and Unconditional Lemma 3.26 (`MuEdgeLoc`)

You are executing Round **W14** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W13** is running concurrently on `Wilken2021MuBase*.lean`.
- Write **ONLY** files with prefix `Wilken2021TSFull` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021TSFull.lean` and clean splits `Wilken2021TSFull*.lean`) and `lanes/openai/W14-ts-sound/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021MuBase*.lean`, any W1–W12 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1450–1605 (§3.2: Def 3.19–3.26, Lemmas 3.21, 3.26) and lines 1110–1135 (Lemma 2.51).
2. Prior integrated W12 Lean files & report (read-only; already compiled in `.lake/build/lib/lean`):
   - `lanes/openai/W12-ts-core/REPORT.md` (especially the exact "Single next step" for MNF last-split + `MuEdgeLoc`!)
   - `lean/LogicUnity/CrossRepo/Wilken2021TS.lean`, `Wilken2021TSAssign.lean`, `Wilken2021TSSound.lean`, `Wilken2021TSFactor.lean`, `Wilken2021TSExt.lean`, `Wilken2021TSCover.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean` (`lemma_2_51_bar`), `Wilken2021FineLoc.lean`, `Wilken2021Log.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Modules: `Wilken2021TSFull*.lean` (importing `Wilken2021TSCover`, `Wilken2021TSExt`, `Wilken2021TSFactor`, `Wilken2021TSSound`)

Close ALL remaining soundness theorems of §3.2 (everything before Lemma 3.22's monotonicity and §3.3's `o`)!

1. **MNF last-split bridge for all `τ ∈ E₁` (including `τ = 1`!):**
   - For `τ : Ordinal.{0}`, `hτ : IsE1 τ`, `α ∈ (τ^ω, infOp τ) ∩ (P \ M)` (i.e. `IsAddPrincipal α`, `¬ IsMultPrincipal α`, `τ ^ ω < α`, `α < infOp τ`):
     - Prove `bar_mnf_split`: writing `x := bar (baseΩ τ) α` and `β := α / x`, prove:
       - `x * β = α`, `IsAddPrincipal x`, `τ ≤ x < α`,
       - **`IsMultPrincipal β`** (`1 < β` and `IsPrincipal (· * ·) β`, i.e. `β = ω^(ω^e)` where `ω^e` is the last additive summand of `log ω α`!),
       - AND `x = ω ^ (lastSplit (log ω α)).1` (so `β` is no larger than the last multiplicative factor of `x`, i.e. `α = x * β` is in true multiplicative normal form!).
     - Note: for `τ ∈ E`, this is already essentially `lemma_2_51_bar` in `Wilken2021BaseFine`; for `τ = 1`, verify directly from `thetaLim_zero_eq_opow` and `Def 2.34` (`bar`) on `baseΩ 1 = stdΩ`!

2. **Full Lemma 3.21(1–4) & `tsBase_mem_TS` & `tsExt_mem_ExtTS`:**
   - Using strong induction on `α` along Def 3.20 + `bar_mnf_split` + `lemma_3_8` (`μ` translation invariance across `α_j` in Clause 2.2!) + W12's `lemma_3_21_mult` and `lemma_3_21_2_step`:
     - Prove **`lemma_3_21_full`** (all four parts of Lemma 3.21 for every `τ ∈ E₁` and every `α ∈ [τ, infOp τ) ∩ P`):
       1. If `α ∈ M`, `tsBase τ α` ends in `α` and every prefix is `tsBase τ α_i` (already `lemma_3_21_1`).
       2. If `α ∉ M` and `α > τ ^ ω`, `tsBase τ α` ends in `α_n ∈ P ∩ [β, α]` with `α_n = w * β` in MNF (`β = α / bar (baseΩ τ) α ∈ M`).
       3. The prefix `(α₁, …, α_{n-1})` is empty or strictly increasing epsilon numbers in `(τ, α)`.
       4. For `1 ≤ i < n`, `α_{i+1} ≤ muBase τ α_i`, and if `α_i < α_{i+1}` then `[α₁, …, α_{i+1}]` is a subsequence of `locList τ α_{i+1}`.
     - Conclude **`tsBase_mem_TS`**: `∀ τ α, IsE1 τ → IsAddPrincipal α → τ ≤ α → α < infOp τ → IsTS τ (tsBase τ α)`!
     - Conclude **`tsExt_mem_ExtTS`**: `∀ α, IsAddPrincipal α → IsExtTS (tsExt α)` (using W12's `tsExt_mem_of_base`!)!

3. **Prove `MuEdgeLoc` → Unconditional Lemma 3.26 (`lemma_3_26`):**
   - Prove **`muEdgeLoc_holds (hα : IsE1 α) : MuEdgeLoc α`**:
     - Recall from `Wilken2021TSCover`: `MuEdgeLoc α` asks that for `α < x < y < infOp α`, `IsEps x`, `IsAddPrincipal y`, and `y ≤ muBase α x`, we have `x ∈ locList α y` (i.e. `x` appears in the `α`-localization of `y`)!
     - Proof hint (clean and direct!): By W10's `lemma_3_7_bounds`, `muBase α x < alphaPlus (baseΩ α) x`! So `x < y < alphaPlus (baseΩ α) x = ϑα(Δ_x + η_x + 1)`!
     - Since `y = ϑα(ξ_y)` lies strictly between `x = ϑα(ξ_x)` and `x⁺ = ϑα(ξ_x + 1)`, compare `x` and `y` via Lemma 2.26 (`thetaLim_lt_thetaLim_iff`): either `ξ_y = ξ_x` (impossible since `x < y`) OR `ξ_y ≥ ξ_x + 1` (then `y < ϑα(ξ_x + 1)` forces `x = ϑα(ξ_x) ≤ ξ_y*`! Wait: `y < ϑα(ξ_x + 1)` and `ξ_x + 1 ≤ ξ_y` forces `y ≤ (ξ_x + 1)* = max(ξ_x*, x) = x`, contradiction!) — NO: `x < y < ϑα(ξ_x + 1)` forces `ξ_y < ξ_x + 1` AND `x ≤ ξ_y*` (because if `ξ_y* < x`, then `ξ_y ≤ ξ_x` gives `y ≤ x`!)!
     - **BINGO!!** `x < y < x⁺` IMMEDIATELY forces **`ξ_y < ξ_x + 1` and `x ≤ ξ_y*`**, i.e., `x ∈ P_α(y)` or `x` is bounded below `y` in `locNext`! In fact by W3's `loc_lex` / `loc_between` (Lemma 2.33 / 2.35): since `y ∈ (x, x⁺)` has `x < y` and `arg0 y ≤ arg0 x`, `x` MUST appear in `loc (baseΩ α) y` (check `locNext`: at the last `loc_i < x`, `x ∈ P(y)` or `x ≤ (arg0 y)*`, so the next localization step hits `x` or passes through `x` — even simpler: use `loc_prefix_between` / Lemma 2.36 from `Wilken2021FineLoc`!!)!
   - Combine `muEdgeLoc_holds` with W12's `isMuCover_subseq_loc_iff` to prove **unconditional Lemma 3.26 (`lemma_3_26`)**: every strictly increasing `μ`-covering from `α` to `β` is a subsequence of `locList α β`!

## Verification & Report
- Use `check_lean` (with `build_olean: true` for any multi-file chain) on all `Wilken2021TSFull*.lean` files.
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W14-ts-sound/REPORT.md`.
