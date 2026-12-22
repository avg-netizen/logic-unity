# W8 — Clean-Room Wilken 2021 §3.1 Base Commutation (Lemmas 3.4 & 3.13) and §1/§3.2 `τ^∞ ∈ Im(υ)` & `υseg`

You are executing Round **W8** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W7** is running concurrently on `Wilken2021BaseFine.lean` and `Wilken2021Iota.lean`.
- Do **NOT** import, read, create, or edit `Wilken2021BaseFine.lean` or `Wilken2021Iota.lean`.
- Do **NOT** edit any W1–W6 files (`Wilken2021Hull/Theta/OneInf/R2Bridge/Compare/Segment/EndExt/Limit/LimCompare/Subterm/Localization/FineLoc/Log/FineLex/BaseChange/BaseAdd/BaseLoc/Chi/Upsilon.lean`) or `lakefile.toml`.
- Create **ONLY** your target files below (and `lanes/wilken2021/W8-chi-base/REPORT.md`).
- Keep any auxiliary `BT` helper lemmas (e.g. `BT` commutation with `lvl`, `%`, `IsSupPtAt`, `logend`) `private` inside your files so merging W7 + W8 in W9 has zero name collisions.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
   - lines 240–330 (Def 1.5, Theorem 1.8)
   - lines 1255–1375 (Def 3.3, Lemma 3.4, Def 3.11, Lemma 3.13, Def 3.15)
   - lines 1520–1555 (Def 3.23 `υseg`).
2. Prior W5 & W6 reports & Lean files (do not edit):
   - `lanes/wilken2021/W5-base-change/REPORT.md`
   - `lanes/wilken2021/W6-chi-upsilon/REPORT.md` (especially "Single next step for W7" and the two open items in `Wilken2021Upsilon`!)
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseChange.lean`, `Wilken2021BaseAdd.lean`, `Wilken2021BaseLoc.lean`, `Wilken2021Chi.lean`, `Wilken2021Upsilon.lean`.

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module 1: `lean/LogicUnity/CrossRepo/Wilken2021ChiBase.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseLoc` and `LogicUnity.CrossRepo.Wilken2021Chi`.
1. **Lemma 3.4 (`χσ ∘ π_{σ,τ} = χτ` and `χ̌σ ∘ π_{σ,τ} = χ̌τ`):**
   - For `L : Ladder Ω`, `L' : Ladder Ω'`, `hE : ω ^ Ω 0 = Ω 0`, `hE' : ω ^ Ω' 0 = Ω' 0`, and `BT Ω Ω' n α α'`:
     - Prove `BT` commutes with `tEnd`, `thArg`, `lvl Ω i`, `(· % Ω (i + 1))`, `logend` (note: check carefully when `logend` commutes — at `σ, τ ∈ E`, `1 < Ω 0` and `1 < Ω' 0`, so `end(x) = 1 ↔ end(x') = 1`, hence `logend x = 0 ↔ logend x' = 0`! Even better, prove `BT` commutes with `logend` on `Tτ[σ] ∩ Ω₁` for `σ, τ ∈ E`!), and `IsSupPtAt Ω i`!
     - Use W6's walk architecture (`chiStep` / `ChiHits`): show `BT Ω Ω' n x x' → ∃ m, BT Ω Ω' m (chiStep Ω x) (chiStep Ω' x')`, and `x = Ω 0 ↔ x' = Ω' 0` (by `BT.Omega0` + `BT.inj`). Hence `chiStep` walks match step-by-step with NO termination proof needed!
     - Conclude **Lemma 3.4**:
       - `BT.chi_eq` / `lemma_3_4` (`chi Ω' α' = chi Ω α`, and `chi Ω' (baseT Ω Ω' α) = chi Ω α` for `α ∈ TSub Ω (Ω' 0)`),
       - `lemma_3_4_dual` (`chiDual Ω' (baseT Ω Ω' α) = chiDual Ω α`).
2. **Lemma 3.13 (`̺^τ_α ∈ Tτ[σ]` and `π_{σ,τ}(̺^τ_α) = ̺^σ_{π_{σ,τ}(α)}`):**
   - For `L : Ladder Ω`, `L' : Ladder Ω'`, `hE : ω ^ Ω 0 = Ω 0`, `hE' : ω ^ Ω' 0 = Ω' 0`, and `BT Ω Ω' n α α'` with `α < oneInf Ω` (or `α < Ω 1`):
     - Prove `BT` commutes with `ω ^ ·` (on `< Ω 1`, using `thetaLim_zero_eq_opow` or direct ordinal exponentiation / `logend` on `Tτ[σ]` — check what's cleanest!), `logend`, `limPart`, `(· % ω)`, and multiplication by `Ω 0` (`Ω 0 * ξ` — note that for `τ ∈ E`, `τ * ξ` is a normal-form sum of `τ * ω^e = ω^(τ + e)` or directly `BT` preserves `logend α = λ + k`, `τ * λ`, and `τ * k`!).
     - Prove **Lemma 3.13**:
       - `BT.rhoOp_comm`: `∃ m, BT Ω Ω' m (rhoOp Ω α) (rhoOp Ω' α')` (which immediately yields `rhoOp Ω α ∈ TSub Ω (Ω' 0)` AND `baseT Ω Ω' (rhoOp Ω α) = rhoOp Ω' (baseT Ω Ω' α)`!).
       - `lemma_3_13_mem` & `lemma_3_13_eq`.
   - Also check whether `lemma_3_4` and `lemma_3_13` need `Ω' 0 < Ω 0` at all (W5 showed `BT` works for arbitrary ladders — if `lemma_3_4` and `lemma_3_13` hold for arbitrary `σ, τ ∈ E` without `σ < τ`, state them in that stronger form and deduce the `σ < τ` corollary!).

### Module 2: `lean/LogicUnity/CrossRepo/Wilken2021UpsilonInf.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseLoc` and `LogicUnity.CrossRepo.Wilken2021Upsilon`.
Close **both** open items from W6's report and formalize **Def 3.23 (`υseg`)**!
1. **Ladder-independence of `oneInf` (closing W6 open item #4):**
   - Prove `oneInf_eq_of_base_eq (L : Ladder Ω) (L' : Ladder Ω') (h0 : Ω 0 = Ω' 0) : oneInf Ω = oneInf Ω'`!
   - Proof idea (super clean!): By W5's `BT.iso` with `Ω 0 = Ω' 0`, `baseT Ω Ω'` is a strictly increasing bijection from `TLim Ω 0 ∩ Iio (Ω 1) = Iio (oneInf Ω)` (by W2's `TLim_zero_iff_lt_oneInf`) onto `TLim Ω' 0 ∩ Iio (Ω' 1) = Iio (oneInf Ω')`. Any order-isomorphism between two initial segments `Iio a` and `Iio b` of `Ordinal` must be the identity, so `a = b`!
   - Deduce `infOp_eq_oneInf (L : Ladder Ω) (hτ : IsE1 (Ω 0)) : infOp (Ω 0) = oneInf Ω` (for EVERY ladder with base `τ`, not just `baseΩ τ`!).
2. **Every `τ^∞` lies in `Im(υ)` (closing W6 open item #3, Wilken p. 22 before Def 3.15 & p. 25 after Def 3.23):**
   - First prove `infOp_mono_le`: if `σ, τ ∈ E₁` and `σ ≤ τ < infOp σ`, then **`infOp τ = infOp σ`**!
     - Hint (check this carefully!):
       - `infOp σ ≤ infOp τ` because `σ ≤ τ` gives `BT (baseΩ τ) (baseΩ σ)` surjective from `TSub (baseΩ τ) σ ⊆ TLim (baseΩ τ) 0` onto `TLim (baseΩ σ) 0`, and `BT` is order-preserving on initial segments (or directly show `α ≤ π_{τ,σ}(α)` by induction on `BT` for `σ ≤ τ`! Wait: since `baseT (baseΩ σ) (baseΩ τ)` is a strictly increasing map `Iio (infOp σ) → Iio (infOp τ)`, any strictly increasing map `f : Iio a → Iio b` satisfies `x ≤ f x` for all `x < a`, hence `a ≤ b`!! THAT IS 5 LINES!).
       - For the reverse `infOp τ ≤ infOp σ`: since `τ < infOp σ` and `infOp σ` is closed under `ϑ^σ`, we need `infOp τ ≤ infOp σ` (i.e. `τ^∞ ≤ σ^∞` whenever `σ ≤ τ < σ^∞`). Think carefully about the cleanest semantic proof! Using `oneInf_eq_of_base_eq`, we can pick BOTH ladders `Ω` (base `σ`) and `Ω'` (base `τ`) to have the **exact same cardinals `Ω k = Ω' k` for all `k ≥ 1`** (take `baseΩ τ` and replace index `0` by `σ`!). Then compare hulls `C^n_m` for `Ω` and `Ω'`! Since `τ < oneInf Ω`, there is a finite stage `N` with `τ ∈ Hull Ω N 0 (oneInf Ω)`, so by induction on `k`, `Hull Ω' k m α ⊆ Hull Ω (N + k) m α`? CAREFUL: `ϑ'^m` starts from `τ`, whereas `ϑ^m` starts from `σ`, and `Hull Ω' 0 α` starts with `Iio τ ⊆ Hull Ω N ...` — verify whether `C'^{k}_m(α) ⊆ C^{N+k}_m(α)` works directly or via `C^n_m` monotonicity! If `τ ∈ C^N_0(0)` (for `n ≥ N`? Wait: `τ < oneInf Ω` means `τ < ϑ^N_0(0)` for some `N`!). Check `Wilken2021Hull.lean` and `Wilken2021OneInf.lean` carefully — this could be a gorgeous ~40-line hull inclusion proof!
   - Deduce:
     - `infOp_eq_of_mem_Ico (hσ : IsE1 σ) (hτ : IsE1 τ) (h1 : σ ≤ τ) (h2 : τ < infOp σ) : infOp τ = infOp σ`
     - `infOp_eq_upsilon_succ (hτ : IsE1 τ) (h1 : upsilon ξ ≤ τ) (h2 : τ < upsilon (ξ + 1)) : infOp τ = upsilon (ξ + 1)`
     - `infOp_mem_range_upsilon (hτ : IsE1 τ) : infOp τ ∈ Set.range upsilon`
     - `no_upsilon_between_infOp (hτ : IsE1 τ) : ∀ ζ, ¬ (τ < upsilon ζ ∧ upsilon ζ < infOp τ)`
     - `infOp_eps0 : infOp (eps0) = oneInf stdΩ` (concrete corollary if convenient!).
3. **Definition 3.23 (`upsilonSeg` = `υseg`):**
   - Define `upsilonSeg (α : Ordinal) : Ordinal × ℕ` giving `(λ, m)` with `λ = 0 ∨ Order.IsSuccLimit λ`, `upsilon (λ + m) ≤ α < upsilon (λ + m + 1)`.
   - Prove `upsilonSeg_spec`, `upsilonSeg_unique`, `upsilonSeg_mono` (lexicographic monotonicity on `α ≤ β`), `upsilonSeg_eq_zero_iff` (`α < upsilon 1`), and `infOp_eq_upsilonSeg` (`∀ τ, IsE1 τ → infOp τ = upsilon ((upsilonSeg τ).1 + (upsilonSeg τ).2 + 1)`).

## Rules & Verification
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`.
- Zero warnings/errors on your new files when running:
  ```bash
  cd /home/other/storage/projects/palace2/projects/logic-unity/lean && \
    /home/other/storage/projects/palace2/projects/gemini-mcp/.lean/leanprover-lean4-v4.32.0-rc1/bin/lake build \
    LogicUnity.CrossRepo.Wilken2021ChiBase LogicUnity.CrossRepo.Wilken2021UpsilonInf
  ```
- Include `#print axioms` at the end of each new module for every public theorem and confirm every single one prints ONLY `[propext, Classical.choice, Quot.sound]`.
- Do **NOT** run `git add`, `git commit`, or `git push`, and do **NOT** delete any files.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `/home/other/storage/projects/palace2/projects/logic-unity/lanes/wilken2021/W8-chi-base/REPORT.md` listing exact theorem names, any Wilken paper discrepancies found, and verbatim `#print axioms` summary.
