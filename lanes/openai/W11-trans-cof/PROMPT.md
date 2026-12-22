# W11 — Clean-Room Wilken 2021 §2.3 Final Completion: Full Lemma 2.48(e), Lemma 2.49, and Lemma 2.50(1,3,4)

You are executing Round **W11** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W10** is running concurrently on `Wilken2021Mu.lean`.
- Write **ONLY** `lean/LogicUnity/CrossRepo/Wilken2021Cof.lean` (and optional `Wilken2021Cof*.lean` if splitting helps cleanly, prefix `Wilken2021Cof`) and `lanes/openai/W11-trans-cof/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021Chi.lean`, `Wilken2021Upsilon.lean`, `Wilken2021ChiBase.lean`, `Wilken2021UpsilonInf.lean`, `Wilken2021Mu.lean`, any W1–W9 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 945–1135 (§2.3: Lemmas 2.46–2.51).
2. Prior integrated W7 & W9 Lean files (read-only; already compiled in `.lake/build/lib/lean`):
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean` (`BT.bar_comm`, `BT.fineLoc_comm`, `BT.zetaDeg_comm`, `lemma_2_51`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Iota.lean` (`TRestr`, `IT`, `iotaT`, `iotaInv`, `alphaPlus`, `lambdaOp`, `lemma_2_47`, `lambdaOp_base_comm`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Trans.lean` (`alphaPlus_eq_thetaLim_alpha`, `iotaT_argD_lt_alphaPlus`, `lambdaOp_lt_alphaPlus'`, `TRestr_trans`, `theta_trans`, `argD_trans`, `tail_trans`, `zetaDeg_trans`, `lambdaOp_trans`).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module: `lean/LogicUnity/CrossRepo/Wilken2021Cof.lean`
Imports `LogicUnity.CrossRepo.Wilken2021Trans`.

Close the remaining four theorems of Wilken 2021 §2.3!

1. **Full Lemma 2.48(e) (`lambdaOp_base_comm_full` — including `argD Ω α ≠ 0`!):**
   - For `L : Ladder Ω`, `L' : Ladder Ω'`, `hτE : ω ^ Ω 0 = Ω 0`, `hσE : ω ^ Ω' 0 = Ω' 0`, `BT Ω Ω' n α α'`, `IsTheta0 Ω α`, `Ω 0 < α`, and ladders `Lα : Ladder Ωα` (`Ωα 0 = α`), `Lα' : Ladder Ωα'` (`Ωα' 0 = α'`):
   - Prove **`∃ k, BT Ω Ω' k (lambdaOp Ω Ωα α) (lambdaOp Ω' Ωα' α')`**, hence `lambdaOp Ω Ωα α ∈ TSub Ω (Ω' 0)` AND `baseT Ω Ω' (lambdaOp Ω Ωα α) = lambdaOp Ω' Ωα' (baseT Ω Ω' α)`!
   - Proof hint for `argD Ω α ≠ 0`: W7 proved `BT.argD_comm` (`BT Ω Ω' i Δ Δ'`) and `BT.zetaDeg_comm`. Show `BT Ω Ω'` commutes with `IT` (more precisely: when `Ωα` shares upper cardinals with `Ω` and `Ωα'` with `Ω'`, `ι_{τ,α}(Δ) < α⁺ < oneInf Ω` is already in `Tτ[σ]` and `BT Ω Ω'` maps `ι_{τ,α}(Δ)` to `ι_{σ,α'}(Δ')`, using `TRestr_trans` / `IT` + `BT` commutation!).

2. **Lemma 2.50(3) and Lemma 2.50(4) (fine-localization invariance under translation on `(α, α⁺)`):**
   - Setup from `Wilken2021Trans`: `L : Ladder Ω`, `M : Ladder A`, `s : ∀ i, A (i+1) = Ω (i+1)`, `hτ : ω ^ Ω 0 = Ω 0`, `ht : IsTheta0 Ω (A 0)`, `hne : argD Ω (A 0) ≠ 0`, `β ∈ (A 0, alphaPlus Ω (A 0)) ∩ P`.
   - **`bar_trans` (Lemma 2.50(3))**: `bar Ω β = bar A β`!
     - Use W9's `theta_trans`, `argD_trans`, `tail_trans` (which gives `c = 0` or `c = A 0` with `argE Ω β = c + argE A β`)! Note the edge case `bar A β = A 0` corresponds to `bar Ω β = A 0` too — check both cases of Def 2.34 carefully!
   - **`fineLoc_trans` (Lemma 2.50(4))**: The `Ω`-fine-localization of `β` is the concatenation of the `Ω`-fine-localization of `α = A 0` with the `A`-fine-localization of `β` (i.e., `fineLen Ω β = fineLen Ω (A 0) + fineLen A β`, `fineLoc Ω β i = fineLoc Ω (A 0) i` for `i ≤ fineLen Ω (A 0)`, and `fineLoc Ω β (fineLen Ω (A 0) + j) = fineLoc A β j` for `j ≤ fineLen A β`)!
   - *(Note: Also check whether `bar_trans` holds for `τ = 1` as well as `τ ∈ E` — if `hτ : IsE1 (Ω 0)` works cleanly, state it for `IsE1 (Ω 0)`!)*

3. **Lemma 2.49 (cofinality characterization of `λ^τ_α`):**
   - Let `α = ϑτ(Δ + η) ∈ Tτ`, `α > τ` (`IsTheta0 Ω α`, `Ω 0 < α`), and `λ < lambdaOp Ω Ωα α`.
   - Case 1 (`α ∈ Lim(E)` — i.e., `argD Ω α ≠ 0` and `∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ ω ^ γ = γ`, or equivalently `argE Ω α ≠ 0` and `IsSuccLimit (argE Ω α)`? Check exact condition in Wilken: `α ∈ Lim(E)` iff `Δ > 0` and `α` is a limit of epsilon numbers, which by `IsTheta0` means `η` is a limit ordinal or `η = 0` and `Δ` is a limit of multiples of `Ω₁` or `ϑ₁`-limit!):
     - Prove: `∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ ω ^ γ = γ ∧ ∃ (Lγ : Ladder (baseΩ γ)), ...` — wait: don't even need `baseΩ`! Just use existential `γ ∈ (u, α) ∩ E` with `∃ Ωγ, Ladder Ωγ ∧ Ωγ 0 = γ ∧ λ ≤ baseT Ωγ Ωα (lambdaOp Ω Ωγ γ)` (note `π_{γ,α}⁻¹ = π_{α,γ} = baseT Ωγ Ωα` by W5's `BT.flip`!!)!
   - Case 2 (`α ∉ Lim(E)`):
     - Prove: `∀ u < α, ∃ γ, u < γ ∧ γ < α ∧ IsPrincipal (· + ·) γ ∧ ∀ (Ωγ : ℕ → Ordinal.{0}), Ladder Ωγ → Ωγ 0 = γ → λ ≤ lambdaOp Ω Ωγ γ` (in fact for `α ∉ Lim(E)`, `λ^τ_γ = ζ^τ_γ` for `γ` near `α` doesn't even depend on `Ωγ`!).
   - State cleanly in both `∀ u < α, ∃ γ, ...` cofinality form and `sSup` equality form if convenient!

4. **Lemma 2.50(1) (cofinality characterization of `ᾱ`):**
   - For `α = ϑτ(Δ + η) ∈ Tτ`, `α > τ`:
   - Case 1 (`α ∈ E`, i.e. `argD Ω α ≠ 0`):
     - `bar Ω α` is the **maximum** of `{τ} ∪ {γ ∈ (τ, α) ∩ E | π_{γ,α}⁻¹(λ^τ_γ) ≥ λ^τ_α}`!
       - i.e., (a) if `bar Ω α > τ`, then `ω ^ (bar Ω α) = bar Ω α` and `lambdaOp Ω Ωα α ≤ baseT Ωbar Ωα (lambdaOp Ω Ωbar (bar Ω α))`, and
       - (b) for every `γ ∈ (bar Ω α, α) ∩ E`, `baseT Ωγ Ωα (lambdaOp Ω Ωγ γ) < lambdaOp Ω Ωα α`!
   - Case 2 (`α ∉ E`, i.e. `argD Ω α = 0`):
     - `bar Ω α` is the **maximum** of `{τ} ∪ {γ ∈ (τ, α) ∩ P | λ^τ_γ ≥ λ^τ_α}`!
       - i.e., (a) if `bar Ω α > τ`, `lambdaOp Ω Ωα α ≤ lambdaOp Ω Ωbar (bar Ω α)`, and
       - (b) for every `γ ∈ (bar Ω α, α) ∩ P`, `lambdaOp Ω Ωγ γ < lambdaOp Ω Ωα α`!
   - *(Note: Part (b) of Lemma 2.50(1) is literally the engine for Lemma 3.10 in §3.1! Making parts (a) and (b) crystal-clear standalone theorems will make W12 effortless!)*

## Verification & Report
- Use `check_lean` on `Wilken2021Cof.lean` (and any `Wilken2021Cof*.lean`).
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W11-trans-cof/REPORT.md`.
