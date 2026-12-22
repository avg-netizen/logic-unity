# W7 — Clean-Room Wilken 2021 §2.3 Completion: `π_{σ,τ}` on `·̄`/`ζ`, `ι_{τ,α}`, `λ^τ_α`, and Translation (Lemmas 2.45–2.51)

You are executing Round **W7** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W8** is running concurrently on `Wilken2021ChiBase.lean` and `Wilken2021UpsilonInf.lean`.
- Do **NOT** import, read, create, or edit `Wilken2021Chi.lean`, `Wilken2021Upsilon.lean`, `Wilken2021ChiBase.lean`, or `Wilken2021UpsilonInf.lean`.
- Do **NOT** edit any W1–W5 files (`Wilken2021Hull/Theta/OneInf/R2Bridge/Compare/Segment/EndExt/Limit/LimCompare/Subterm/Localization/FineLoc/Log/FineLex/BaseChange/BaseAdd/BaseLoc.lean`) or `lakefile.toml`.
- Create **ONLY** your target files below (and `lanes/wilken2021/W7-iota-lambda/REPORT.md`).
- Keep any generic helper lemmas on `BT` that are not public §2.3 theorems `private` (so merging W7 + W8 in W9 has zero name collisions).

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 930–1135 (§2.3: Def 2.43–2.45, Lemmas 2.44–2.51).
2. Prior W4–W5 reports & Lean files (do not edit):
   - `lanes/wilken2021/W5-base-change/REPORT.md` (especially the exact roadmap in "Single next step for W6" for `·̄` and `ζ` commutation!)
   - `lean/LogicUnity/CrossRepo/Wilken2021FineLoc.lean`, `Wilken2021Log.lean`, `Wilken2021FineLex.lean`, `Wilken2021BaseChange.lean`, `Wilken2021BaseAdd.lean`, `Wilken2021BaseLoc.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module 1: `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseLoc`.
1. **Complete Lemma 2.44 & Lemma 2.50.2 (`π_{σ,τ}` commutes with `·̄`, `fineLoc`, and `ζ` for `σ ∈ E`, i.e. `ω ^ Ω' 0 = Ω' 0`, and `L : Ladder Ω`, `L' : Ladder Ω'`):**
   - Transfer the split `ξ = Δ + η` (`lvl`, `% Ω 1`) and `lastSplit` across `BT Ω Ω'`.
   - Transfer `IsSupPt Ω Δ η` (for `η > 1`, via `lemma_2_30`, `BT.inv_theta`, `BT.star_comm`, `BT.lt_iff`, and `BT.flip`), and `end(η) = 1 ↔ end(π η) = 1` (using `1 < Ω' 0`).
   - Prove `BT.bar_comm` (`π(ᾱ) = (π α)‾`), `BT.fineLoc_comm`, `BT.fineLen_comm`, and `BT.zetaDeg_comm` (`π(ζ^τ_α) = ζ^σ_{π α}`) for `σ ∈ E` (also verify `BT.bar_mem` / `ᾱ ∈ Tτ[σ]` and `ζ^τ_α ∈ Tτ[σ]`).
   - *(Optional bonus)*: formalize W5's counterexample showing `ζ` / `·̄` commutation fails at `σ = 1`.
2. **Lemma 2.51** (`ω^ζ` in `Tτ ∩ (τ, τ^∞)`):
   - For `ζ < α = ω^ζ ∈ (τ, τ^∞)`, express `α = ϑτ(1 + (-τ + ζ) - e_ζ)` (or equivalent clean Lean form matching `Wilken2021Log.thetaLim_zero_eq_opow` and `lemma_2_41`).
   - Commutation `π_{σ,τ}(ω^ζ) = ω^{π_{σ,τ}(ζ)}` for `σ ∈ E ∩ τ` and `ζ ∈ Tτ[σ]`.
   - For `α ∈ P \ M` (i.e. `ζ = ζ' + ω^ζ_k` non-principal), `zetaDeg Ω α = ζ_k` and `bar Ω α = ω^ζ'`.

### Module 2: `lean/LogicUnity/CrossRepo/Wilken2021Iota.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseFine`.
1. **Definition 2.45 (`Tτ↾α`, `ι_{τ,α}`, `λ^τ_α`):**
   - For a ladder `Ω` (`τ = Ω 0`), an epsilon number `α = ϑτ(Δ + η) ∈ Tτ` with `Δ > 0` (equivalently `ω ^ α = α` and `τ < α < oneInf Ω`), and a ladder `Ωα` with `Ωα 0 = α` (remember: just like `BT`, prove the structural theorems for **any** ladder `Lα : Ladder Ωα` with `Ωα 0 = α`!):
   - Define `TRestr Ω α := {β | TLim Ω 0 β ∧ starLim Ω 0 β < α}` (Wait: verify from Wilken Def 2.45 + footnote 1 whether `Tτ↾α` means `∀ θ-term` / `PSet Ω 0 0 β ⊆ Iio α` or `starLim Ω 0 β < α`! Check carefully: if `β = θ₀(ξ) ≥ α`, `starLim Ω 0 β` is `β*` or `β` itself? Footnote 1 says "`Tτ↾α` does not contain any `ϑτ`-terms which are `≥ α`", which means `β` has no `ϑ₀`-subterm `≥ α`, i.e. `PSet Ω 0 0 β ⊆ Iio α` or `starLim Ω 0 β < α` depending on how `β*` is defined on `β < Ω₁`! Check `Wilken2021Subterm.lean` carefully and use the exact right predicate!)
   - Define `IT Ω Ωα : ℕ → Ordinal → Ordinal → Prop` (mirroring `BT`, with `par : ξ < α → IT Ω Ωα 0 ξ ξ`, normal-form `add`, and shifted `theta : ξ < thetaLimSup Ω (k + 2) → IT Ω Ωα n ξ ξ' → IT Ω Ωα (n + 1) (thetaLim Ω (k + 1) ξ) (thetaLim Ωα k ξ')`), and `iotaT Ω Ωα β : Ordinal`!
   - Define `alphaPlus Ω α := thetaLim Ω 0 (arg0 Ω α + 1)` (`α⁺ = ϑτ(Δ + η + 1)`).
   - Define `lambdaOp Ω Ωα α := if argD Ω α ≠ 0 then iotaT Ω Ωα (argD Ω α) + zetaDeg Ω α else zetaDeg Ω α` (`λ^τ_α`).
2. **Lemma 2.46(a):**
   - `IT.lt_iff`, `IT.unique`, `IT.inj`, `IT.add_dom`, `IT.flip` (inverse), exact domain `= TRestr Ω α` (`IT.total`, `IT.tsub`), surjectivity onto `TLim Ωα 0` (`IT.surj`) — so `ι_{τ,α}` is a `(<, +)`-isomorphism `Tτ↾α ≃ Tα`!
   - `iotaT_argD_lt_alphaPlus`: `ι_{τ,α}(Δ) < α⁺` (verify carefully whether `α⁺ = ϑα(ι_{τ,α}(Δ))` or `ι_{τ,α}(Δ) < ϑα(0)`? Check Wilken line 1001: "`α⁺ = ϑτ(Δ+η+1) = ϑα(Δ)`" — wait, check if `Δ` in `ϑα(Δ)` is `ι_{τ,α}(Δ)` or if `ι_{τ,α}(Δ) < α⁺`!).
3. **Lemma 2.47:**
   - For `τ < γ < α` with `γ, α ∈ Tτ ∩ E ∩ Ω₁` and ladders `Ωγ` (`Ωγ 0 = γ`), `Ωα` (`Ωα 0 = α`): `ι_{τ,γ} = π_{γ,α} ∘ ι_{τ,α}` on `Tτ↾γ`, and the image of `ι_{τ,α} ↾ Tτ↾γ` is `Tα[γ]`.
4. **Lemma 2.48(a, b, d, e)** (and as much of **Lemmas 2.49–2.50(1,3,4)** as fits cleanly!):
   - `lambdaOp_eq_zero_iff` (`λ^τ_α = 0 ↔ α ∉ Lim(P)` / `¬ IsLimitPrincipal α`),
   - `lambdaOp_lt_alphaPlus` (`λ^τ_α < α⁺`),
   - `lambdaOp_base_comm` (Lemma 2.48(e): `π_{σ,τ}(λ^τ_α) = λ^σ_{π_{σ,τ}(α)}` for `σ, τ ∈ E`, `α ∈ Tτ[σ] ∩ (τ, τ^∞) ∩ P`),
   - Semantic ordinal translation on `[α, α⁺)` (`Tτ↾α⁺` vs `Tα↾α⁺`: since we work directly with ordinals, prove that `Tτ` and `Tα` agree on `(α, α⁺)` and preserve `λ` and `·̄` — Lemma 2.48(d), Lemma 2.50(3, 4), and Lemma 2.49 / 2.50(1) if time permits!).

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on your new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021BaseFine LogicUnity.CrossRepo.Wilken2021Iota
  ```
- Include `#print axioms` at the end of each new module for every public theorem and confirm every single one prints ONLY `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W7-iota-lambda/REPORT.md` listing exact theorem names, any Wilken paper discrepancies found, and verbatim `#print axioms` summary.
