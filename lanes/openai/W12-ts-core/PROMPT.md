# W12 — Clean-Room Wilken 2021 §3.2 Tracking Sequences (`TS_τ`, `RS_τ`, `λ-TS`, `ts_τ`, Lemma 3.21, Extended `ts`, `μ`-Coverings)

You are executing Round **W12** of the clean-room, ordinal-only Lean 4 formalization of **Gunnar Wilken (2021), *Pure $\Sigma_2$-elementarity beyond the core***, inside `/home/other/storage/projects/palace2/projects/logic-unity`.

**Concurrent-lane isolation (CRITICAL):** Round **W11** is running concurrently on `Wilken2021Cof*.lean`.
- Write **ONLY** files with prefix `Wilken2021TS` under `lean/LogicUnity/CrossRepo/` (e.g., `Wilken2021TS.lean` and optional clean splits like `Wilken2021TSAssign.lean` / `Wilken2021TSCover.lean`) and `lanes/openai/W12-ts-core/REPORT.md`.
- Do **NOT** import, read, or touch `Wilken2021Cof*.lean`, any W1–W10 file, or `lakefile.toml`.

## Sources to read first
1. Wilken 2021 text: `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt` — lines 1390–1620 (§3.2: Def 3.16–3.26, Lemmas 3.21, 3.22, 3.26).
2. Prior integrated W3–W10 Lean interfaces (read-only; already compiled in `.lake/build/lib/lean`):
   - `lean/LogicUnity/CrossRepo/Wilken2021Mu.lean`, `Wilken2021MuNormal.lean`, `Wilken2021MuLaws.lean` (`muOp`, `muBase`, `muExt`, `lemma_3_7_bounds`, `lemma_3_8`, `muOp_independent`, `lemma_3_14a`–`d`)
   - `lean/LogicUnity/CrossRepo/Wilken2021UpsilonInf.lean` (`upsilonSeg`, `upsilonSeg_spec`, `infOp_eq_upsilonSeg`)
   - `lean/LogicUnity/CrossRepo/Wilken2021Localization.lean`, `Wilken2021FineLoc.lean`, `Wilken2021FineLex.lean` (`loc`, `locLen`, `bar`, `fineLoc`, `lemma_2_40`)
   - `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean` (`lemma_2_51_bar` for `P \ M` decomposition!).

## Mission & Deliverables (namespace `LogicUnity.CrossRepo.Wilken2021`)

### Modules: `Wilken2021TS*.lean` (importing `Wilken2021Mu`)
Keep the design clean, semantic, and modular (using `List Ordinal.{0}` for sequences, with a clean lexicographic strict order `SeqLexLT` on `List Ordinal.{0}`!).

1. **Definitions 3.16, 3.17, 3.18 (`IsTS`, `IsRS`, `IsLamRS`, `IsLamTS`, `IsExtRS`, `IsExtTS`):**
   - Define `IsMultPrincipal (α : Ordinal.{0}) : Prop := IsPrincipal (· * ·) α ∧ 1 < α` (or check Mathlib's `IsPrincipal (· * ·)` — note `α ∈ M` in Wilken means `α = ω^(ω^ξ)` for some `ξ`, i.e., `1 < α` and `IsPrincipal (· * ·) α`, equivalently `ω ≤ α` and `∀ β < α, ∀ γ < α, β * γ < α`! Verify `1` and `ω` edge cases carefully!).
   - Define `IsEps (α : Ordinal.{0}) : Prop := ω ^ α = α`.
   - **Def 3.16 (`IsTS τ s`)** for `τ : Ordinal.{0}` (with `τ = 0` defaulting to `τ = 1`, i.e. `τ' := max τ 1`):
     - `s = (α₁, …, αₙ)` is nonempty, every entry `< infOp τ'`,
     - `α₁, …, αₙ₋₁` are epsilon numbers with `τ' < α₁ < … < αₙ₋₁`,
     - `αₙ` is additive principal with `αₙ ≥ τ'` if `n = 1` and `αₙ > 1` if `n > 1`,
     - `α_{i+1} ≤ muBase τ' α_i` for every `i ∈ {1, …, n - 1}`.
   - **Def 3.17 (`IsRS τ r`)**: `r` is obtained by dropping the last element of a `τ`-tracking sequence (equivalently `r = []` or strictly increasing epsilon numbers in `(τ', infOp τ')` with `r_{i+1} ≤ muBase τ' r_i`).
   - **Def 3.18 (`IsLamRS lam r`, `IsLamTS lam s`, `IsExtRS r`, `IsExtTS s`)**: for `lam = 0 ∨ IsSuccLimit lam`, using `upsilon (lam + 1), …, upsilon (lam + m)` prefix and `muExt` / `muBase` (note `muBase` agrees with `muExt` below `infOp`, and `muExt (baseΩ (upsilon (lam + m))) (upsilon (lam + m + 1)) = upsilon (lam + m + 2)`!).
   - Define `SeqLexLT (s t : List Ordinal.{0}) : Prop` (standard strict lexicographic order on lists: strict prefix `s <+ t` OR first differing index `s[k] < t[k]`), and prove `SeqLexLT` is a strict linear order (`irrefl`, `trans`, `trichotomy`).

2. **Definitions 3.19 & 3.20 (`tsMult`, `tsBase`, `tsExt`) — Tracking Sequence Assignment:**
   - **Def 3.19 (`tsMult τ α`)**: for `τ ∈ E₁`, `α ∈ M ∩ (τ, τ^∞)`, using `loc (baseΩ τ) α`:
     - If there is a largest index `i ∈ {1, …, locLen - 1}` with `α ≤ muBase τ (loc_i)`, then `tsMult τ α := tsMult τ (loc_i) ++ [α]`, else `[α]`.
     - Note `loc_i < α` so well-founded recursion on `α` (or `locLen`) is immediate!
     - Also `tsBase τ (infOp τ) := [infOp τ]`.
   - **Def 3.20 (`tsBase τ α`)**: for `τ ∈ E₁`, `α ∈ [τ, τ^∞) ∩ P`:
     - If `α ∈ M` and `τ < α`: `tsMult τ α`.
     - Else if `α ≤ τ ^ ω` (note `τ = 1` gives `α ≤ ω`, wait — check `1 ^ ω = 1`! In Wilken Def 3.20 clause 1: "`α ≤ τ^ω`"? Wait: at `τ = 1`, `1^ω = 1`, whereas for `α = ω` we have `ω ∈ M` anyway! Check `α = 1`: `1 ≤ 1^ω`, `ts₁(1) = [1]`, and for `τ ∈ E`: `τ < α ≤ τ^ω` means `α = τ^n` or `α = τ^ω`! Verify carefully in Lean!).
     - Else: `ᾱ = bar (baseΩ τ) α ∈ [τ, α)` and `α = ᾱ * β` with `β ∈ M` and `1 < β` (by W7's `lemma_2_51_bar`! Verify `α = ᾱ * β` cleanly!). Let `(α₁, …, αₙ) = tsBase τ ᾱ` and `α₀ := τ`:
       - Clause 2.1: if `αₙ ∈ E` and `αₙ > αₙ₋₁` and `β ≤ muBase τ αₙ`, then `(α₁, …, αₙ, β)`.
       - Clause 2.2: otherwise, for `j ∈ {1, …, n}` define `s_j := if α_j < β then tsBase α_j β else [α_j * β]`, pick `i₀ := max ({1} ∪ {j ∈ {2, …, n} | s_j.head ≤ muBase τ α_{j-1}})`, and return `(α₁, …, α_{i₀-1}) ++ s_{i₀}`!
     - Note well-foundedness: in Clause 2, `ᾱ < α` and `β < α` (since `ᾱ ≥ τ ≥ 1` and for `ᾱ = 1`, `α = β ∈ M` already went to Def 3.19!), so strong well-founded recursion on `α : Ordinal.{0}` makes `tsBase` 100% total and clean!
   - **Def 3.24 (`tsExt α`)**: extended `ts` on all additive principal numbers `α ∈ P` using `upsilonSeg α = (lam, m)` (from W8's `Wilken2021UpsilonInf`)!

3. **Lemma 3.21 (soundness & structural properties of `tsBase`):**
   - For `τ ∈ E₁` and `α ∈ [τ, τ^∞) ∩ P`, with `tsBase τ α = [α₁, …, αₙ]`:
     1. If `α ∈ M` (`τ < α` or `α = τ`), `αₙ = α` and `tsBase τ α_i = [α₁, …, α_i]` for `1 ≤ i ≤ n`.
     2. If `α = ᾱ · ξ ∉ M` (normal multiplicative decomposition), `αₙ ∈ P ∩ [ξ, α]` and `αₙ = (αₙ / ξ) · ξ` (i.e. ends with factor `ξ` in MNF).
     3. `[α₁, …, αₙ₋₁]` is empty or strictly increasing epsilon numbers in `(τ, α)`.
     4. For `1 ≤ i < n`, `α_{i+1} ≤ muBase τ α_i`, and if `α_i < α_{i+1}` then `[α₁, …, α_{i+1}]` is a subsequence of `loc (baseΩ τ) α_{i+1}`.
     - Conclude **`tsBase_mem_TS`**: `IsTS τ (tsBase τ α)` (and **`tsExt_mem_ExtTS`**: `IsExtTS (tsExt α)` for all `α ∈ P`!).

4. **Definition 3.25 & Lemma 3.26 (`μ`-coverings) — and Lemma 3.22 (`tsBase` strict lex-monotonicity) if it fits cleanly without needing Lemma 3.10!**
   - **Def 3.25 (`IsMuCover τ α β s`)**: `s = [α₀, …, αₙ]` with `α₀ = α`, `αₙ = β`, `[α₁, …, αₙ] ∈ TS_α`, and `α < α₁ ≤ muBase τ α` if `n > 0`.
   - **Lemma 3.26 (`isMuCover_subseq_loc`)**: any `μ`-covering from `α` to `β` is a subsequence of `loc (baseΩ α) β`!
   - **Lemma 3.22 (`tsBase_strictMono_lex`)**: if time/turns permit (and if it does not require Lemma 3.10 — if any subcase needs Lemma 3.10, record the exact conditional hypothesis cleanly or leave for W13!).

## Verification & Report
- Use `check_lean` (with `build_olean: true` for any multi-file chain) on all `Wilken2021TS*.lean` files.
- Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `set_option`, zero warnings/errors.
- Append `#print axioms` for EVERY public theorem at the end of each module and confirm all print ONLY `[propext, Classical.choice, Quot.sound]`.
- Write a concise, honest, graded (`[Lean]`/`[paper]`/`[open]`) report to `lanes/openai/W12-ts-core/REPORT.md`.
