# W15 — Clean-Room Wilken 2021 §3.2 Evaluation Machinery: `mts`, `α̂`, `sk`, `h`, Lemmas 3.29/3.31/3.32, and Evaluation Function `o` (Def 3.27–3.35)

You are executing Round **W15** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W14** is running concurrently on `Wilken2021TSFull*.lean`.
- Write **ONLY** files with prefix `Wilken2021Eval` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021Eval.lean` and clean splits `Wilken2021Eval*.lean`) and `lanes/openai/W15-eval-o/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021TSFull*.lean`, any W1–W13 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1575–1735 (§3.2: Def 3.25–3.35, Lemmas 3.29, 3.31, 3.32, Theorem 3.36).
2. Prior integrated W12–W13 Lean interfaces (read-only; already compiled in `.lake/build/lib/lean`):
   - `lean/LogicUnity/CrossRepo/Wilken2021TS.lean`, `Wilken2021TSAssign.lean`, `Wilken2021TSSound.lean`, `Wilken2021TSCover.lean`, `Wilken2021TSExt.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021MuBase.lean` (`lemma_3_10`, `muOp_raise_mem`), `Wilken2021Mu.lean`, `Wilken2021MuLaws.lean` (`lemma_3_7_bounds`, `lemma_3_14a`–`d`).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Modules: `Wilken2021Eval*.lean` (importing `Wilken2021TSCover`, `Wilken2021TSExt`, `Wilken2021MuBase`)

Build the complete §3.2 evaluation machinery (**Defs 3.27–3.35**, **Lemmas 3.29, 3.31, 3.32**) so that W16 can prove **Theorem 3.36** (`o(ts(α)) = α`, `ts(o(s)) = s`, strict lex-isomorphism `P ≃ TS`)!

1. **Definitions 3.27 & 3.28 (`mts`) and Lemma 3.29:**
   - **Def 3.28 (`mts α β`)**: for `α ∈ E ∩ (τ, τ^∞)` (note `mts` only depends on `α` and `β`, using `locList α β` and `muBase`!), if there is a least index `i < locLen (baseΩ α) β` such that `loc_i < β ≤ muBase α loc_i` (note: check `i = 0` gives `α < β ≤ muBase τ α`! Wait — Wilken Def 3.28 line 1588 says "`α_i < β ≤ μ^τ_{α_i}`", where for `i = 0` we have `α_0 = α` and `μ^τ_α` depends on `τ`, while for `i > 0` by `lemma_3_8` `μ^τ_{α_i} = μ^α_{α_i}`! So parameterize `mts τ α β` cleanly by `τ`, `α`, `β`!), then `mts τ α β := mts τ α loc_i ++ [β]`, else `[α]`.
   - **Lemma 3.29(1,2,3)**:
     - (2) For `α ∈ M ∩ (τ, τ^∞)`, `tsMult τ α` is the longest `μ`-covered subsequence of `locList τ α` ending in `α` (`maxCov_eq_tsMult`)!
     - (3) `mts τ α β` reaches `β` (i.e. `(mts τ α β).getLast? = some β`) iff there exists a strictly increasing `μ`-covering from `α` to `β` inside `locList α β`, and in that case `mts τ α β` is the shortest (and lex-maximal) such `μ`-covering!

2. **Definition 3.30 (`hatOp` = `α̂`), Lemma 3.31, and Lemma 3.32:**
   - **Def 3.30 (`hatOp τ α`)**:
     - For `τ ∈ E₁` and `α ∈ (τ, infOp τ) ∩ E`: `hatOp τ α := sInf {γ | IsMultPrincipal γ ∧ α < γ ∧ tsBase α γ = [γ] ∧ muBase τ α < γ}` (note this set is nonempty because `alphaPlus (baseΩ τ) α` — or `infOp α` — is in it! Verify nonemptiness and `hatOp τ α ≤ alphaPlus (baseΩ τ) α`!).
     - For `α = upsilon ξ` (`ξ > 0`), `hatOpExt α := upsilon (ξ + 1)`; otherwise `hatOpExt α := hatOp (upsilon (upsilonSeg α).1 ... ) α` (using `upsilonSeg`!).
   - **Lemma 3.31 (`lemma_3_31`)**:
     - For `α ∈ (τ, infOp τ) ∩ E` and `β ∈ (α, muBase τ α] ∩ E`: `hatOp α β ≤ hatOp τ α`!
     - And **`lambdaOp (baseΩ τ) (baseΩ α) α < hatOp τ α`**!
   - **Lemma 3.32 (`lemma_3_32`)**:
     - For `α ∈ E ∩ (τ, infOp τ)` and `β ∈ M ∩ [α, infOp α)`:
       `mts τ α β` reaches `β` ↔ `β < hatOp τ α` ↔ (`β = α` ∨ `(tsBase α β).head! ≤ muBase τ α`)!

3. **Definitions 3.33, 3.34, 3.35 (`sk`, `hOp`, `evalO` = `o`):**
   - **Multiplicative normal form decomposition (`mnfFactors β : List Ordinal.{0}`)** for `β ∈ P`:
     - Every `β ∈ P` (`β = ω ^ e`) splits uniquely into `β = β₁ * … * β_k` with `β₁ ≥ … ≥ β_k` in `M` (`β = 1` gives `[]` or `[1]`; `β > 1` gives nonempty weakly decreasing list of `IsMultPrincipal` factors corresponding to the Cantor normal form of `log ω β`!). Prove existence, product equality, and `mnfHead β`, `mnfTail β` cleanly!
   - **Def 3.33 (`sk β γ`)** for `β ∈ M_{>1}` and `γ ∈ E`:
     - Maximal sequence `[δ₁, …, δ_l]` with `δ₁ = γ` and while `δ_i ∈ E_{> δ_{i-1}}` and `β ≤ muExt ... δ_i`, `δ_{i+1} := muOp ... δ_i * β`? WAIT — check Wilken line 1641–1644 VERY CAREFULLY!!
       - Line 1641 says `δ_{i+1} = μ_{δ_i} · β` — wait, line 1643 clarifies: "one obtains the ordinal `μ_{δ_i} · β` by **skipping the factors strictly below `β` from the multiplicative normal form of `μ_{δ_i}`**"!
       - OH!! GOOD CATCH!! In Wilken's notation `α ·_β` or `μ_{δ_i} · β`? Wait: if `μ_{δ_i} = MNF γ₁ · … · γ_r` and `β ≤ μ_{δ_i}`, what is the ordinal obtained by skipping factors `< β` and multiplying by `β`? For `β = ω` (line 1645: "if `β = ω`, `δ_{i+1} = μ_{δ_i}`"!!): every factor of `μ_{δ_i}` is `≥ ω = β`, so skipping factors `< ω` leaves `μ_{δ_i}` unchanged! In general, for `β = ω^(ω^e) ∈ M_{>1}`: writing `log ω (μ_{δ_i}) = a + b` where all summands of `a` are `≥ ω^e` and all summands of `b` are `< ω^e`, `ω^a * β = ω^(a + ω^e)` — wait: if `b = 0` (`ω^e ∣ log ω (μ_{δ_i})`), does it multiply by `β` or keep `ω^a`?! Look at line 1645: when `β = ω`, `δ_{i+1} = μ_{δ_i}`, NOT `μ_{δ_i} · ω`!! So it is `truncMNF μ_{δ_i} β` = the prefix of MNF factors of `μ_{δ_i}` that are `≥ β` (which is `μ_{δ_i}` when `β = ω`, and equals `μ_{δ_i} / (tail < β)` when `μ_{δ_i}` has factors `< β`)! CHECK Wilken [17] / lines 1635–1647 VERY CAREFULLY and verify the exact formula!
     - Termination of `sk`: prove `sk` terminates (e.g. by height or by `ts` / `μ`-bound, or bound by `locLen` / ordinal induction on `alphaPlus` — remember `muBase τ δ < δ⁺` and `δ_{i+1} ≤ muBase ... δ_i` strictly decreases `ht` or `argD`! Check the simplest terminating measure!).
   - **Def 3.34 (`hOp β α γ`)**: combining `mts` and `sk` cleanly!
   - **Def 3.35 (`evalO : List Ordinal.{0} → Ordinal.{0}`)** (`o(s)`):
     - Define `evalO` cleanly on `TS` (using `lSeq` or well-founded recursion on the exact Wilken measure `lSeq` — prove well-foundedness of `(lSeq, <lex)` on `[h]^{≤ h}` first, which is a finite-width lexicographic order on bounded lists of naturals, hence trivially well-founded!)!
     - Prove the 4 defining equations of Def 3.35 as rewrite lemmas (`evalO_base`, `evalO_case2`, `evalO_case3`, `evalO_case4`) and `evalO_isAddPrincipal`!

## Verification & Report
- Use `check_lean` (with `build_olean: true` for any multi-file chain) on all `Wilken2021Eval*.lean` files.
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W15-eval-o/REPORT.md`.
