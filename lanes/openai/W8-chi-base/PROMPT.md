# W8 — Clean-Room Wilken 2021 §3.1 Base Commutation (Lemmas 3.4 & 3.13) and §1/§3.2 `τ^∞ ∈ Im(υ)` & `υseg`

You are executing Round **W8** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W9** is running concurrently on `Wilken2021Trans.lean`.
- Write **ONLY** `lean/LogicUnity/CrossRepo/Wilken2021ChiBase.lean`, `lean/LogicUnity/CrossRepo/Wilken2021UpsilonInf.lean`, and `lanes/openai/W8-chi-base/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021Trans.lean`, any W1–W7 file, or `lakefile.toml`.
- Keep any generic helper lemmas `private` unless they are named target theorems below.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`:
   - lines 240–330 (Def 1.5, Theorem 1.8)
   - lines 1255–1375 (Def 3.3, Lemma 3.4, Def 3.11, Lemma 3.13, Def 3.15)
   - lines 1520–1555 (Def 3.23 `υseg`).
2. Prior integrated W5–W7 Lean files (read-only — W7's `Wilken2021BaseFine` ALREADY proves `BT.split_comm`, `BT.lastSplit_comm`, `BT.log_comm`, `BT.logend_comm`, `BT.isSupPt_comm`, `lemma_2_51_comm`!):
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Chi.lean`
   - `lean/LogicUnity/CrossRepo/Wilken2021Upsilon.lean`
   - `lanes/wilken2021/W6-chi-upsilon/REPORT.md`

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Module 1: `lean/LogicUnity/CrossRepo/Wilken2021ChiBase.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseFine` and `LogicUnity.CrossRepo.Wilken2021Chi`.
1. **Lemma 3.4 (`χσ ∘ π_{σ,τ} = χτ` and `χ̌σ ∘ π_{σ,τ} = χ̌τ`):**
   - For `L : Ladder Ω`, `L' : Ladder Ω'`, `hE : ω ^ Ω 0 = Ω 0`, `hE' : ω ^ Ω' 0 = Ω' 0`, and `BT Ω Ω' n α α'`:
     - Show `BT` commutes with `tEnd`, `thArg`, `lvl Ω i` & `(· % Ω (i + 1))` at arbitrary level `i : ℕ`, `IsSupPtAt Ω i` at arbitrary level `i : ℕ`, and `ChiDown Ω i` (reusing `BT.logend_comm` / `BT.lastSplit_comm` from `Wilken2021BaseFine`!).
     - Use W6's walk architecture (`chiStep` / `ChiHits`): prove `BT Ω Ω' n x x' → ∃ m, BT Ω Ω' m (chiStep Ω x) (chiStep Ω' x')`, and `x = Ω 0 ↔ x' = Ω' 0` (by `BT.Omega0` + `BT.inj`). Hence `chiStep` walks match step-by-step with NO termination proof needed!
     - Conclude **Lemma 3.4**:
       - `BT.chi_eq` / `lemma_3_4` (`chi Ω' α' = chi Ω α`, and `chi Ω' (baseT Ω Ω' α) = chi Ω α` for `α ∈ TSub Ω (Ω' 0)`),
       - `lemma_3_4_dual` (`chiDual Ω' (baseT Ω Ω' α) = chiDual Ω α`).
     - State in the stronger arbitrary-ladder form (`hE`, `hE'`, no `σ < τ` needed!) and also provide the `σ < τ` corollary if helpful.
2. **Lemma 3.13 (`̺^τ_α ∈ Tτ[σ]` and `π_{σ,τ}(̺^τ_α) = ̺^σ_{π_{σ,τ}(α)}`):**
   - For `L : Ladder Ω`, `L' : Ladder Ω'`, `hE : ω ^ Ω 0 = Ω 0`, `hE' : ω ^ Ω' 0 = Ω' 0`, and `BT Ω Ω' n α α'` with `α < oneInf Ω` (or `α < Ω 1`):
     - Using `BT.logend_comm` (from `Wilken2021BaseFine`) and `lemma_2_51_comm` (or direct `BT` commutation with `limPart`, `% ω`, and `Ω 0 * ·`), prove **Lemma 3.13**:
       - `BT.rhoOp_comm`: `∃ m, BT Ω Ω' m (rhoOp Ω α) (rhoOp Ω' α')`
       - `lemma_3_13_mem`: `TSub Ω (Ω' 0) (rhoOp Ω α)`
       - `lemma_3_13_eq`: `baseT Ω Ω' (rhoOp Ω α) = rhoOp Ω' (baseT Ω Ω' α)`.

### Module 2: `lean/LogicUnity/CrossRepo/Wilken2021UpsilonInf.lean`
Imports `LogicUnity.CrossRepo.Wilken2021BaseFine` and `LogicUnity.CrossRepo.Wilken2021Upsilon`.
Close **both** open items from W6's report and formalize **Def 3.23 (`υseg`)**!
1. **Ladder-independence of `oneInf`:**
   - Prove `oneInf_eq_of_base_eq (L : Ladder Ω) (L' : Ladder Ω') (h0 : Ω 0 = Ω' 0) : oneInf Ω = oneInf Ω'`!
   - Proof idea: By W5's `BT.iso` with `Ω 0 = Ω' 0`, `baseT Ω Ω'` is a strictly increasing bijection from `TLim Ω 0 ∩ Iio (Ω 1) = Iio (oneInf Ω)` (by W2's `TLim_zero_iff_lt_oneInf`) onto `TLim Ω' 0 ∩ Iio (Ω' 1) = Iio (oneInf Ω')`. Any order-isomorphism between two initial segments of `Ordinal` is the identity, so `oneInf Ω = oneInf Ω'`.
   - Deduce `infOp_eq_oneInf (L : Ladder Ω) (hτ : IsE1 (Ω 0)) : infOp (Ω 0) = oneInf Ω`.
2. **Every `τ^∞` lies in `Im(υ)` (Wilken p. 22 before Def 3.15 & p. 25 after Def 3.23):**
   - Prove `infOp_mono_le`: if `σ, τ ∈ E₁` and `σ ≤ τ`, then `infOp σ ≤ infOp τ` (using `BT (baseΩ σ) (baseΩ τ)` strictly increasing on `Iio (infOp σ) → Iio (infOp τ)`!).
   - Prove `infOp_le_of_lt_infOp`: if `σ, τ ∈ E₁` and `σ ≤ τ < infOp σ`, then **`infOp τ ≤ infOp σ`**, hence **`infOp τ = infOp σ`**!
     - Hint: By `oneInf_eq_of_base_eq`, choose ladders `Ω` (base `σ`) and `Ω'` (base `τ`) sharing the exact same cardinals `Ω (k + 1) = Ω' (k + 1)` for all `k` (e.g. `baseΩ τ` with index `0` replaced by `σ`). Then compare `Hull Ω` and `Hull Ω'` directly (since `τ < oneInf Ω` lies in some finite stage `Hull Ω N 0 ...` or `τ < theta Ω N 0 ...`, verify by induction on stages/levels that `theta Ω' k m α ≤ theta Ω (N + k) m α` or `Hull Ω' k m α ⊆ Hull Ω (N + k) m α`!).
   - Deduce:
     - `infOp_eq_of_mem_Ico (hσ : IsE1 σ) (hτ : IsE1 τ) (h1 : σ ≤ τ) (h2 : τ < infOp σ) : infOp τ = infOp σ`
     - `infOp_eq_upsilon_succ (hτ : IsE1 τ) (h1 : upsilon ξ ≤ τ) (h2 : τ < upsilon (ξ + 1)) : infOp τ = upsilon (ξ + 1)`
     - `infOp_mem_range_upsilon (hτ : IsE1 τ) : infOp τ ∈ Set.range upsilon`
     - `no_upsilon_between_infOp (hτ : IsE1 τ) : ∀ ζ, ¬ (τ < upsilon ζ ∧ upsilon ζ < infOp τ)`.
3. **Definition 3.23 (`upsilonSeg` = `υseg`):**
   - Define `upsilonSeg (α : Ordinal) : Ordinal × ℕ` giving `(λ, m)` with `(λ = 0 ∨ Order.IsSuccLimit λ)` and `upsilon (λ + m) ≤ α ∧ α < upsilon (λ + m + 1)`.
   - Prove `upsilonSeg_spec`, `upsilonSeg_unique`, `upsilonSeg_mono` (lexicographic monotonicity), `upsilonSeg_eq_zero_iff` (`α < upsilon 1`), and `infOp_eq_upsilonSeg` (`∀ τ, IsE1 τ → infOp τ = upsilon ((upsilonSeg τ).1 + (upsilonSeg τ).2 + 1)`).

## Verification & Report
- Use `check_lean` on both modules (`Wilken2021ChiBase.lean` and `Wilken2021UpsilonInf.lean`).
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W8-chi-base/REPORT.md`.
