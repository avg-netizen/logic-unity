# W9 — Clean-Room Wilken 2021 §2.3 Completion: `ι_{τ,α}(Δ) < α⁺`, Semantic Translation on `[α, α⁺)`, and Lemmas 2.48–2.50

You are executing Round **W9** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W8** is running concurrently on `Wilken2021ChiBase.lean` and `Wilken2021UpsilonInf.lean`.
- Write **ONLY** `lean/LogicUnity/CrossRepo/Wilken2021Trans.lean` (and optional helper `Wilken2021TransCof.lean` if splitting helps cleanly, prefix `Wilken2021Trans`) and `lanes/openai/W9-trans-lambda/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021Chi.lean`, `Wilken2021Upsilon.lean`, `Wilken2021ChiBase.lean`, `Wilken2021UpsilonInf.lean`, any W1–W7 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 945–1115 (Def 2.45, Lemmas 2.46–2.50, translation `t^τ_α` and `t^α_τ`).
2. Prior integrated W7 Lean files (read-only):
   - `lanes/wilken2021/W7-iota-lambda/REPORT.md`
   - `lean/LogicUnity/CrossRepo/Wilken2021Iota.lean` (defines `TRestr`, `IT`, `iotaT`, `iotaInv`, `alphaPlus`, `lambdaOp`, proves `IT.iso`, `lemma_2_47`, `lambdaOp_eq_zero_iff`, `lambdaOp_lt_alphaPlus` conditional on `ι_{τ,α}(Δ) < α⁺`, and `lambdaOp_base_comm` for `argD = 0`).
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean` (proves `BT.bar_comm`, `BT.zetaDeg_comm`, `BT.fineLoc_comm`, `lemma_2_51`).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module: `lean/LogicUnity/CrossRepo/Wilken2021Trans.lean`
Imports `LogicUnity.CrossRepo.Wilken2021Iota`.

Complete ALL remaining §2.3 theorems!

1. **Key ordinal translation identity & second half of Lemma 2.46(a) (`ι_{τ,α}(Δ) < α⁺`):**
   - Let `L : Ladder Ω`, `hτ : IsE1 (Ω 0)` (or `ω ^ Ω 0 = Ω 0` where needed), `α = thetaLim Ω 0 (Δ + η)` (`IsTheta0 Ω α`, `Δ = argD Ω α ≠ 0`, so `α ∈ E` and `Ω 0 < α < oneInf Ω`), and `Lα : Ladder Ωα` with `Ωα 0 = α`.
   - Recall Wilken line 1001: **`α⁺ = ϑτ(Δ + η + 1) = ϑα(ι_{τ,α}(Δ))`** (Wait: check carefully! Since `Δ = Ω₁ · ξ` is a nonzero multiple of `Ω₁`, `ι_{τ,α}(Δ) = iotaT Ω Ωα Δ` lies in `TLim Ωα 0 ∩ Iio (Ωα 1)`? Wait: check what `thetaLim Ωα 0 (iotaT Ω Ωα Δ)` equals! For `α = ε₀ = ϑ₁(Ω₁)`: `Δ = Ω₁`, `η = 0`, `α⁺ = ϑ₁(Ω₁ + 1) = ε₁`, while `ι_{1,ε₀}(Ω₁) = ε₀`, and `ϑ_{ε₀}(ε₀) = ω^{ε₀ + 1}`?? WAIT A SECOND!! CHECK THAT!!
     - For `α = ε₀ = ϑ₁(Ω₁)`: `Δ = Ω₁ = ϑ₁(0)`? No! `Ω₁ = thetaLim Ω 1 0`!
     - Under `IT`, `thetaLim Ω 1 0` maps to `thetaLim Ωα 0 0 = Ωα 0 = α = ε₀`!
     - Then `thetaLim Ωα 0 (iotaT Ω Ωα (Ω₁)) = ϑ_{ε₀}(ε₀) = ω^{ε₀ + 1} < ε₁ = ϑ₁(Ω₁ + 1)`!
     - WHOA!! Look closely at Wilken line 1001 vs `Δ`: in `α⁺ = ϑτ(Δ + η + 1)`, what IS `α⁺`?
       In Wilken [55] / 2021, **`α⁺`** is the **least epsilon number strictly above `α`** (`ϑτ(Δ + η + 1)` is `ϑτ(Ω₁ + 1) = ε₁` ONLY when `Δ = Ω₁`, whereas in general for `Δ > 0`, `ϑτ(Δ + η + 1)` is the next value of `ϑτ(Δ + ·)`, which IS `ε_{α'}` = the next fixed point of `ϑτ(Δ' + ·)`? No! For `α = ϑτ(Ω₁) = ε₀`: `ϑτ(Ω₁ + 1)` is `ε₁ = ϑ_{ε₀}(Ω₁)`!!).
     - **CRITICAL CHECK!** Verify in Lean (do NOT guess!) what `α⁺ = ϑτ(Δ + η + 1)` equals in the `Ωα` system!
       - For `Δ = Ω₁` (`k = 1`, `ξ = 0`): `α = ϑτ(Ω₁) = ε₀`. Then `α⁺ = ϑτ(Ω₁ + 1) = ε₁ = ϑ_{ε₀}(Ω₁)` (`thetaLim Ωα 1 0` is `Ωα 1`, and `thetaLim Ωα 0 (Ωα 1) = ε₁`!).
       - Wait: `ι_{τ,α}(Ω₁) = ε₀ = α < ε₁ = α⁺`!
       - In general, for `α = ϑτ(Δ + η)` with `Δ > 0`: `Ω₁ ∣ Δ`, so `Δ` is a sum of terms `≥ Ω₁` (all `ϑ_k` with `k ≥ 1`).
       - `ι_{τ,α}(Δ)` shifts `ϑ_{k+1} ↦ ϑ_k`, so `ι_{τ,α}(Δ) < Ωα 1` (since `Δ < thetaLimSup Ω 1 = Ω₂`? Wait: `Δ < thetaLimSup Ω 1`, and `thetaLim Ω 0` has `dom = thetaLimSup Ω 1`, so `Δ` can contain `ϑ₁(ζ) < Ω₂` which maps to `ϑα(ι ζ) < Ωα 1`, AND `Δ` can contain `ϑ₂(ζ)` inside `ϑ₁` which maps to `ϑ₁(ι ζ)` inside `ϑα`!).
       - And why is `ι_{τ,α}(Δ) < α⁺ = ϑτ(Δ + η + 1)`?!
         Because in the `Ω` system, `ϑτ(Δ + η + 1)` is a `ϑ₀`-closed ordinal above `α` and above every `ϑ₀`-term `< α⁺` — AND wait: `ϑα(Δ)` in Wilken line 1001 literally means `ϑα(Δ)` with the **SAME `Δ`** (since `Δ` is a multiple of `Ω₁` when `Ω` and `Ωα` share `Ω₁, Ω₂, ...`! Wait: for `α = ε₀ = ϑ₁(Ω₁)`, `ϑ_{ε₀}(Ω₁) = ε₁ = ϑ₁(Ω₁ + 1)`!! THAT'S WHY WILKEN WROTE `α⁺ = ϑτ(Δ + η + 1) = ϑα(Δ)`!!).
       - **BINGO!!** Let's verify that for `α = ε₀ = ϑ₁(Ω₁)`:
         - `Δ = Ω₁`, `η = 0`, `α⁺ = ϑ₁(Ω₁ + 1) = ε₁`.
         - With `Ωα` sharing `Ω_k` for `k ≥ 1` (`Ωα 0 = α`, `Ωα (k+1) = Ω (k+1)`), `ϑα(Δ) = ϑ_{ε₀}(Ω₁) = ε₁ = α⁺`!
         - AND `ι_{τ,α}(Δ) = ϑα(0) = α < ϑα(Ω₁) = α⁺`!
       - What about `α = φ(2, 0) = ϑ₁(Ω₁ · 2)`?
         - `Δ = Ω₁ · 2`, `α⁺ = ϑ₁(Ω₁ · 2 + 1) = φ(2, 1)`.
         - Wait: `ϑα(Ω₁ · 2) = ` least `δ > α` closed under `ϑα(ξ)` for `ξ < Ω₁ · 2`? That IS `φ(2, 1)`!!
         - And `ι_{1,α}(Ω₁ · 2) = α + α < φ(2, 1) = α⁺`!
       - What about `α = Γ₀ = ϑ₁(ϑ₁(Ω₁))`? Wait: `Γ₀ = ϑ₀(ϑ₁(Ω₁))`? No, `Γ₀ = ϑ₀(Ω₁^Ω₁)` = `ϑ₀(ϑ₁(ϑ₁(0)))`!
         - `Δ = ϑ₁(Ω₁)` (actually `ϑ₁(ϑ₁(0))`), `η = 0`, `α⁺ = ϑ₀(Δ + 1)`.
         - `ι_{1,Γ₀}(Δ) = ϑ_{Γ₀}(ϑ_{Γ₀}(0)) = ϑ_{Γ₀}(Γ₀) = ω^{Γ₀ + 1} < Γ₁ = α⁺`!
         - AND `ϑ_{Γ₀}(Δ) = ϑ_{Γ₀}(ϑ₁(ϑ₁(0))) = Γ₁ = α⁺`!!
   - **OH, THAT'S HUGE!!** Verify this exact relationship in Lean when `Ω` and `Ωα` share upper cardinals (`∀ k, Ωα (k + 1) = Ω (k + 1)` — and by W5's `BT`, it even transfers to ANY ladder `Ωα` with `Ωα 0 = α` because `iotaT Ω Ωα Δ < Ωα 1` is independent of the choice of upper cardinals of `Ωα`!).
   - Prove:
     1. **`alphaPlus_eq_thetaLim_alpha`**: When `Ωα 0 = α` and `∀ k, Ωα (k + 1) = Ω (k + 1)`, `alphaPlus Ω α = thetaLim Ωα 0 (argD Ω α)` (or check exact `Δ` identity — check if `Δ` has any parameters `< α` or `ϑ₀`-subterms! Note `Δ = argD Ω α` satisfies `starLim Ω 0 Δ < α`, so every `ϑ₀`-subterm of `Δ` is `< α`, hence `Δ` is ALREADY a valid term in `TLim Ωα 0`!).
     2. **`iotaT_argD_lt_alphaPlus`**: `iotaT Ω Ωα (argD Ω α) < alphaPlus Ω α` (for ANY ladder `Lα : Ladder Ωα` with `Ωα 0 = α` — closing the second half of **Lemma 2.46(a)**!).
     3. **Unconditional Lemma 2.48(b)**: `lambdaOp_lt_alphaPlus'` (`lambdaOp Ω Ωα α < alphaPlus Ω α` for ALL `IsTheta0 Ω α`, `Ω 0 < α`, without any hypothesis!).
     4. **Full Lemma 2.48(e)**: `lambdaOp_base_comm_full` (`π_{σ,τ}(λ^τ_α) = λ^σ_{π_{σ,τ}(α)}` for ALL `α ∈ Tτ[σ] ∩ (τ, τ^∞) ∩ P`, including `Δ > 0`!).
2. **Semantic translation on `[α, α⁺)` (Wilken p. 17–18, Lemma 2.48(d), Lemma 2.50(3, 4)):**
   - When `Ωα 0 = α` and `∀ k, Ωα (k + 1) = Ω (k + 1)`, prove how `thetaLim Ω 0 (Δ + η + ξ)` compares with `thetaLim Ωα 0 (...)` on `(α, α⁺)` (equivalently: for every `β ∈ (α, α⁺) ∩ P`, `β` has a unique `Ω`-representation `ϑτ(Γ + ρ)` AND a unique `Ωα`-representation, and they agree on `λ` and `·̄`!):
     - **Lemma 2.48(d)**: `lambdaOp_trans` (`λ^τ_β = λ^α_β` for `β ∈ (α, α⁺) ∩ P`).
     - **Lemma 2.50(3)**: `bar_trans` (`bar Ω β = bar Ωα β` for `β ∈ (α, α⁺) ∩ P`).
     - **Lemma 2.50(4)**: `fineLoc_trans` (the `τ`-fine-localization of `β ∈ (α, α⁺) ∩ P` is the concatenation of the `τ`-fine-localization of `α` with the `α`-fine-localization of `β`!).
3. **Lemmas 2.49 and 2.50(1)** (cofinality characterization of `λ^τ_α` and `ᾱ`, as far as fits cleanly within turn budget):
   - **Lemma 2.49**: For `α = ϑτ(Δ + η) > τ` and `λ < λ^τ_α`:
     - if `α ∈ Lim(E)`: `α = sup {γ ∈ (τ, α) ∩ E | π_{γ,α}⁻¹(λ^τ_γ) ≥ λ}` (or equivalent `∀ u < α, ∃ γ ∈ (u, α) ∩ E, ...`),
     - otherwise: `α = sup {γ ∈ (τ, α) ∩ P | λ^τ_γ ≥ λ}`.
   - **Lemma 2.50(1)**: `ᾱ = max ({γ ∈ (τ, α) ∩ E | π_{γ,α}⁻¹(λ^τ_γ) ≥ λ^τ_α} ∪ {τ})` if `α ∈ E`, else `max ({γ ∈ (τ, α) ∩ P | λ^τ_γ ≥ λ^τ_α} ∪ {τ})`.

## Verification & Report
- Use `check_lean` on `Wilken2021Trans.lean` (and any `Wilken2021Trans*.lean` helper).
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W9-trans-lambda/REPORT.md`.
