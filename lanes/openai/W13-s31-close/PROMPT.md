# W13 — Clean-Room Wilken 2021 §2.3/§3.1 Closure: Lemma 3.10, Lemma 3.9 (`μ` base commutation), Full Lemma 2.48(e), Lemma 3.5(a) `λ`-clause, and Lemma 2.49

You are executing Round **W13** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W12** is running concurrently on `Wilken2021TS*.lean`.
- Write **ONLY** files with prefix `Wilken2021MuBase` under `lean/LogicUnity/CrossRepo/` (e.g. `Wilken2021MuBase.lean` and optional clean splits like `Wilken2021MuBase249.lean`) and `lanes/openai/W13-s31-close/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021TS*.lean`, any W1–W11 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1020–1060 (Lemma 2.48(e), Lemma 2.49) and lines 1275–1360 (Lemma 3.5(a), Lemma 3.9, Lemma 3.10).
2. Prior integrated W10 & W11 Lean modules (read-only; already compiled in `.lake/build/lib/lean`):
   - `lean/LogicUnity/CrossRepo/Wilken2021Cof.lean` (`bar_rank_ge`, `bar_rank_lt`, `lambdaOp_raise`, `bar_lambda_eps_ge`, `bar_lambda_eps_lt`, `bar_trans`, `fineLoc_trans`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Mu.lean`, `Wilken2021MuNormal.lean`, `Wilken2021MuLaws.lean`, `Wilken2021MuChi.lean`, `Wilken2021MuLambda.lean` (`muOp`, `muOp_from_lambda`, `muOp_independent`, `lemma_3_14a`–`d`, `mu_upper_theta`)
   - `lanes/openai/W10-mu-operators/REPORT.md` (especially the "Single next step" hints for Lemma 3.5(a) and Lemma 3.9!).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module: `lean/LogicUnity/CrossRepo/Wilken2021MuBase.lean`
Imports `LogicUnity.CrossRepo.Wilken2021Cof`, `LogicUnity.CrossRepo.Wilken2021Mu`, and `LogicUnity.CrossRepo.Wilken2021MuLambda`.

Close ALL remaining items of §2.3 and §3.1 in priority order:

1. **Lemma 3.10 (`lemma_3_10`) — HIGHEST PRIORITY (needed immediately for §3.2–3.3 tracking-sequence monotonicity Lemma 3.22!):**
   - For `L : Ladder Ω` (`τ = Ω 0 ∈ E₁`), `α ∈ E ∩ (τ, τ^∞)` (`IsTheta0 Ω α`, `argD Ω α ≠ 0`), `γ ∈ E ∩ (bar Ω α, α)` (`IsTheta0 Ω γ`, `argD Ω γ ≠ 0`, `bar Ω α < γ`, `γ < α`), and ladders `Lα : Ladder Ωα` (`Ωα 0 = α`), `Lγ : Ladder Ωγ` (`Ωγ 0 = γ`):
   - Prove **`baseT Ωγ Ωα (muOp Ω Ωγ γ) ≤ muOp Ω Ωα α`** (and `∃ k, BT Ωγ Ωα k (muOp Ω Ωγ γ) (baseT Ωγ Ωα (muOp Ω Ωγ γ))`, i.e., `muOp Ω Ωγ γ ∈ Tγ[α]`? Wait: `γ < α`, so `Tγ ⊆ Tγ[α]` AUTOMATICALLY — `π_{γ,α}⁻¹ = π_{α,γ} = baseT Ωγ Ωα` is TOTAL on all of `Tγ`!!)!
   - Proof sketch (super direct using W10 + W11!):
     - By W11's `bar_lambda_eps_lt`: `baseT Ωγ Ωα (lambdaOp Ω Ωγ γ) < lambdaOp Ω Ωα α`!
     - By W10's `muOp_from_lambda`: `muOp Ω Ωγ γ = ω ^ (λ_γ / γ + χ^γ(limPart (λ_γ / γ)))` and `muOp Ω Ωα α = ω ^ (λ_α / α + χ^α(limPart (λ_α / α)))`!
     - Use W8's `lemma_3_4` (`χ^α ∘ π_{α,γ} = χ^γ`) + W7's `lemma_2_51_comm` (`π(ω^ζ) = ω^{π ζ}`) + `baseT` commuting with division by base (`γ * q ↦ α * π(q)`):
       - Compare `π_{α,γ}(λ_γ) < λ_α`! Look at `λ_γ / γ` vs `λ_α / α`:
       - `π_{α,γ}(λ_γ) = α * π(q_γ) + π(r_γ) < α * q_α + r_α = λ_α`!
       - So `π(q_γ) ≤ q_α`, and if `π(q_γ) = q_α` then `χ^α(limPart (π q_γ)) = χ^γ(limPart q_γ)` (by Lemma 3.4!), giving `baseT Ωγ Ωα (muOp Ω Ωγ γ) ≤ muOp Ω Ωα α`!
       - Check the `π(q_γ) + 1 = q_α` and `χ = 1` edge case cleanly (`limPart q` is a limit ordinal, so `π(q_γ) < q_α` already implies `π(q_γ) + 1 ≤ q_α`!).
     - **THAT PROOF IS LIKE 40 LINES!**

2. **Commuting `IT`/`BT` square → Full Lemma 2.48(e) AND Lemma 3.9 (`muOp_base_comm`):**
   - Given `L : Ladder Ω`, `L' : Ladder Ω'`, `hτ : ω ^ Ω 0 = Ω 0`, `hσ : ω ^ Ω' 0 = Ω' 0`, `BT Ω Ω' n α α'`, `IsTheta0 Ω α`, `argD Ω α ≠ 0`, and ladders `Lα : Ladder Ωα` (`Ωα 0 = α`), `Lα' : Ladder Ωα'` (`Ωα' 0 = α'`):
   - Prove the commuting square: if `BT Ω Ω' m x x'` and `IT Ω Ωα k x y`, then `∃ k' y' r, IT Ω' Ωα' k' x' y' ∧ BT Ωα Ωα' r y y'` (by induction on `IT` / `BT`!).
   - Furthermore, when `y < alphaPlus Ω α` (e.g. `x = argD Ω α`), show `BT Ω Ω'` agrees with `BT Ωα Ωα'` on `[0, alphaPlus Ω α)` (using W9's `TRestr_trans` / `BT` uniqueness on `Tτ↾α⁺`!).
   - Deduce IMMEDIATELY:
     - **Full Lemma 2.48(e) (`lemma_2_48e`)**: `∃ k, BT Ω Ω' k (lambdaOp Ω Ωα α) (lambdaOp Ω' Ωα' α')` (for ALL `α ∈ Tτ[σ] ∩ (τ, τ^∞) ∩ P`, both `argD = 0` and `argD ≠ 0`!), hence `lambdaOp Ω Ωα α ∈ TSub Ω (Ω' 0)` and `baseT Ω Ω' (lambdaOp Ω Ωα α) = lambdaOp Ω' Ωα' (baseT Ω Ω' α)`.
     - **Full Lemma 3.9 (`lemma_3_9`)**: `∃ k, BT Ω Ω' k (muOp Ω Ωα α) (muOp Ω' Ωα' α')` (for `α ∈ Tτ[σ] ∩ (τ, τ^∞) ∩ E`), hence `muOp Ω Ωα α ∈ TSub Ω (Ω' 0)` and `baseT Ω Ω' (muOp Ω Ωα α) = muOp Ω' Ωα' (baseT Ω Ω' α)`!

3. **Lemma 3.5(a) final clause (`lemma_3_5a_lambda`):**
   - For `L : Ladder Ω`, `hτ : ω ^ Ω 0 = Ω 0`, `IsTheta0 Ω α`, `Ω 0 < α`, `Lα : Ladder Ωα`, `Ωα 0 = α`:
   - Prove **`chi Ω (lambdaOp Ω Ωα α) = chi Ω α`**!
   - Use W10's `Wilken2021MuChi` + `Wilken2021MuLambda` (`mu_upper_theta`) as noted in W10's report:
     - When `argD Ω α = 0`, `λ = ζ^τ_α`: if `ζ = 0` then `chi Ω α = chi Ω 0 = 0 = chi Ω 0`; else `chi Ω α = chi Ω (argE Ω α) = chi Ω (logend (argE Ω α)) = chi Ω ζ`!
     - When `argD Ω α ≠ 0`: if `ζ > 0`, `chi Ω (ι(Δ) + ζ) = chi Ω ζ = chi Ω (argE Ω α) = chi Ω α` (by `chi_add` + `lemma_3_5a_logend`!); if `ζ = 0`, `λ = ι(Δ)` and `chi Ω α = chi Ω Δ`, so we just need **`chi Ω (iotaT Ω Ωα Δ) = chi Ω Δ`** when `Δ = argD Ω α ≠ 0`!

4. **Lemma 2.49 (`lemma_2_49_limEps` and `lemma_2_49_other`)** (if turns remain cleanly after items 1–3):
   - Cofinality characterization of `λ^τ_α`: for every `λ < lambdaOp Ω Ωα α` and every `u < α`, there exists `γ ∈ (u, α)` (in `E` if `α ∈ Lim(E)`, in `P` otherwise) with `λ ≤ baseT Ωγ Ωα (lambdaOp Ω Ωγ γ)` (resp. `λ ≤ lambdaOp Ω Ωγ γ`).

## Verification & Report
- Use `check_lean` on `Wilken2021MuBase.lean` (and any `Wilken2021MuBase*.lean`).
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W13-s31-close/REPORT.md`.
