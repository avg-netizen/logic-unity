# W17 — §3.2 closure: full Lemma 3.22, Lemma 3.31, Theorem 3.36 (partial)

Session 2026-12-16 (Opus 5.5).

**Outcome.**
- **Lemma 3.22 is closed for all of `P`, and `ts : P → TS` is now unconditionally strictly `<lex`-increasing**, and therefore injective.
- **Lemma 3.31 is closed.**
- **Theorem 3.36 is not closed.** 3.36(1),(2) are proved unconditionally on all of `M`, and are shown closed under Def. 3.20.2.1 joins. With 3.22 discharged, 3.36(3) and 3.36(1) are corollaries of 3.36(2).
- What remains open for 3.36 is precisely the Def. 3.20.2.2 insertions, i.e. Def. 3.35 case 3 and case 4 with `n₀ > 0`.

## Files

Only new files were created. No W1–W16 file and no `lakefile.toml` were touched, and no git operations were run.

| module | lines | content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021TSBijectionMono.lean` | 842 | full Lemma 3.22 |
| `lean/LogicUnity/CrossRepo/Wilken2021TSBijectionHat.lean` | 114 | Lemma 3.31 |
| `lean/LogicUnity/CrossRepo/Wilken2021TSBijectionEval.lean` | 449 | Thm 3.36(1),(2) on `M`; Def. 3.35 case 2 |
| `lean/LogicUnity/CrossRepo/Wilken2021TSBijection.lean` | 165 | umbrella: 3.36 structure, join closure, instances |

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021TSBijection` gave `Build completed successfully (3753 jobs)`.
  The four new files produce **0 errors and 0 warnings**.
- There are **52** `#print axioms` lines, one per public theorem. Every one prints `[propext, Classical.choice, Quot.sound]`.
- A grep of the new files finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.

## [Lean] Lemma 3.22, full (`Wilken2021TSBijectionMono`)

- `lemma_3_22_full`: for `τ ∈ E₁` and `α < γ` in `[τ,τ^∞) ∩ P`, `tsτ(α) <lex tsτ(γ)`.
- `baseLexMono_full` is W16's `BaseLexMono (fun _ => True)`.
- `tsExt_strictMono`, `tsExt_injective` and `tsExt_lex_iff` give Def. 3.24 `ts` on all of `P`, with no conditions.

The proof is strong induction on `γ`, simultaneously for every base (`lexBelow_all`). W16 covered
`γ ∈ M ∪ [τ,τ^ω]`. For `γ =NF γ̄·β`, with `γ̄ = ω^W` and `β = ω^Q ∈ M` (`gData`), write `tsτ(γ̄) = (α₁,…,αₙ)`.

- **Claim A** (`join_lex_gt`): `tsτ(γ̄) <lex tsτ(γ)`. The insertion head strictly exceeds the entry it replaces (`tsCandidate_head_gt`). This uses `β ≤ αₙ`, which comes from Lemma 3.21(2) and a new divisibility fact `principal_dvd_add_iff` (`p ∣ a+d ↔ p ∣ d` for principal `p`).
- **Factor steps** (`stepData`): for `α ∈ (γ̄, γ)`, `α =NF ᾱ·c` with `ᾱ ∈ [γ̄, α)`, `c < β`, `log c ∣ log ᾱ`.
  The proof uses `IsLastSplit.append`.
- **Sub-case 2.1** (`inv21`): `tsτ(α) = tsτ(γ̄)⌢v`, and every entry of `v` is below `β`. This is persistence plus multiplicative closure of `β`.
- **Sub-case 2.2, `β ≤ α_{i₀}`** (`invI`): the entry at `i₀` stays in `[α_{i₀}, α_{i₀}·β)`.
- **Sub-case 2.2, `β > α_{i₀} =: x`** (`invII`, the open case from W16). There are two forms. Either `(α₁,…,α_{i₀})` survives, or `tsτ(α) = (α₁,…,α_{i₀-1})⌢ts_x(ξ)` for some `ξ ∈ (x, β) ∩ P` carrying a divisibility invariant. The second form is preserved by two lemmas:
  - the **translation lemma** `tsJoin_shift`: Def. 3.20.2 run above `α_{i₀-1}` in base `τ` equals the same step run in base `x`. This uses W14's `muBase_between`, once the relative result fits under `µτ_{α_{i₀-1}}`.
  - the **factor lemma** `tsBase_mul_factor`: `ts_x(ξ·c)` is one join step from `ts_x(ξ)`, using `bar_mnf_split`.

  The bound `ts_x(ξ) <lex ts_x(β)` is the induction hypothesis at `β < γ` in base `x`. It also supplies the fit condition.
- **Note on the round brief's suggested invariant.** The brief proposed: "`i₀(β₁) ≥ i₀(β)`, and later factors only grow below". Its first half is true: candidate heads are monotone. As stated, though, it does not control later insertions. Those can retreat to position `i₀`, and once the tail has become `cand(α_{i₀},·)`, the comparison has to be made in base `α_{i₀}`. This is what the translation lemma and the base-`x` induction hypothesis do.

## [Lean] Lemma 3.31 (`Wilken2021TSBijectionHat`)

- `lemma_3_31_1`: `hatOp α β ≤ hatOp τ α` for every `β ∈ E ∩ (α, µτ_α]`. `α̂` itself lies in `hatSet α β`.
  The tool is `single_above_mu`: a `γ ∈ M` with `ts_α(γ) = (γ)` lies above `µ^α_π` for each epsilon `π ∈ (α,γ)`.
- `hatOp_base_indep`: `hatOp τ β = hatOp α β`. So the base of `β̂`, which the paper suppresses, does not matter.
- `lemma_3_31_2`: `lambdaOp (baseΩ τ) (baseΩ α) α < hatOp τ α`. By `mu_normal`, `λ = α·(x+k) + ζ`, with `x+k ≤ µ < α̂` and `ζ < α`. Multiplicative closure of `α̂` finishes it.
- `lemma_3_31` bundles both clauses.
- The paper's side condition `α ∉ Im(υ)` is not needed in this base-relative form.

## Theorem 3.36 (`Wilken2021TSBijectionEval`, `Wilken2021TSBijection`)

**[Lean] Unconditional.**
- `thm_3_36_mult`: for every `α ∈ M ∩ P`, in every υ-segment, `o(ts α) = α`, `Acc EvalCall (ts α)`, and `ts(o(ts α)) = ts α`.
  - The key lemma is `tsBase_step_single`, base change along the Def. 3.19 µ-parent chain: consecutive chain entries have singleton relative `ts`.
  - `evalPrev_take` and `evalBlocks_single` then show that every W15 `evalBlocks` block is a singleton. So `lSeq = (1,…,1)` and `n₀ = 0`, which is case 4. `mult_ge_powOmega` excludes `M ∩ (γ, γ^ω)`.
- `thm_3_36_join21` / `thm_3_36_join21_seg`: 3.36(1), together with termination, passes from `ω^W` to `α` whenever `tsτ(α) = tsτ(ω^W)⌢ω^Q`, i.e. a Def. 3.20.2.1 join. This is via Def. 3.35 case 2 (`evalO_snoc_case2`).
- `thm_3_36_instances` bundles the M case with W16's segment roots, the `υ_{λ+n+1}·ξ` band (`ξ ≤ υ_{λ+n+1}`), and everything below `ε₀`.

**[Lean] Logical structure, with 3.22 discharged.**
- `evalO_tsExt_iff`: pointwise, 3.36(1) at `α` ⟺ 3.36(2) at `ts(α)`.
- `thm_3_36_1_of_2`: (2) ⟹ (1).
- `thm_3_36_2_iff`: (2) ⟺ (1) ∧ `ts` is onto `TS`.
- `thm_3_36_3_mono_of_2` and `thm_3_36_3_cont_of_2`: (2) ⟹ (3), both halves.
- `evalO_lex_iff_of`: on the set where (1) holds, `o` preserves and reflects `<lex`.

**[paper] Audit.** On `M`, W15's `evalO` agrees with Def. 3.35 case 4, `n₀ = 0`. On 2.1 joins it agrees with case 2. No mismatch was found. Two points worth recording:
- The band `γ < α < γ^ω` with `α/γ > γ` is not covered by `thm_3_36_quot`. By the paper it should be case 2, since `mnfHead(α/γ) ≤ γ`; the MNF-head bound is not yet in Lean.
- Def. 3.35 case 3 fires exactly when the 2.1 test `β ≤ µ_{αₙ}` holds for a two-factor last entry. That is why 2.2 joins land in case 4 with `n₀ > 0`.

## [open] What remains for Milestone 1

1. **3.36(1) across Def. 3.20.2.2 insertions.** The case `i₀ = n` with `β ≤ αₙ`, where `ts = (…, αₙ·β)`, is likely next. If `mnfHead(αₙ) ≤ αₙ₋₁` it is again case 2; that needs an `mnfHead(x·β) = mnfHead(x)` lemma. Otherwise, and for `i₀ < n`, it needs case 4 with `n₀ > 0`. That requires the `hOp`/`sk`/`mts` facts: Lemma 3.29 in full, Lemma 3.32 in full beyond W15's `lemma_3_32_head`/`_single`, and the inverse property of `hOp` with respect to the insertion of Def. 3.20.2.2. **Lemma 3.31 is now available for this.**
2. **Surjectivity of `ts` onto `TS`.** By `thm_3_36_2_iff`, item 1 plus surjectivity gives all of 3.36. (2) then gives (3) via the lemmas above.
3. `Core(R₂)` slice: no special shortcut was found for `P ∩ [1, oneInf stdΩ]`. It is segment `(0,0)`, so `ts = ts¹`, and it needs the same item 1.
4. Def. 3.37 (`κ`, `ν`) is not started.
