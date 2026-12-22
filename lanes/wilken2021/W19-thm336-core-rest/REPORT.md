# W19 — Theorem 3.36: discharging `CoreRest`

Session 2026-12-16 (Opus 5.5).

## Outcome

- **Full unconditional Theorem 3.36 is still open.** This round did not reach `core_rest` or the
  exports `thm_3_36_full`, `thm_3_36_acc`, `thm_3_36_1`, `thm_3_36_2`, `thm_3_36_3_*`.
- W18's `CoreRest` (Def. 3.35 cases 3 and 4) is now reduced in Lean to **`CoreRest42`**: Def. 3.35
  case 4 with `n₀ > 0`, *only* its TS-membership and its lift (Thm. 3.20 case 4.2 of [59]).
  `thm_3_36_full_of_rest42` proves all five clauses of 3.36 from `CoreRest42`.
- **Closed unconditionally this round, on all of `λ-TS`:**
  - **Def. 3.35 case 3, complete** (`core_case3`). This is the TS-membership of
    `h_{β₂}(α⌢β₁) = α⌢sk_{β₂}(β₁)` and the lift `ts(x·β') = α⌢β` ([59] Thm. 3.20 case 3).
  - **Def. 3.35 case 4 with `n₀ = 0`, complete** (`core_case4_zero`): `ts(β) = α⌢β` at every fixed
    point of `o` ([59] Thm. 3.20 case 4.1).
  - **The case-4 order drop** (`case4_lex`): `h_{β₁}(α↾_{n₀-1}⌢γ) <lex α⌢β`. It holds for every
    `α⌢β`, not only on `TS`.
- The bonus (§3.3, Def. 3.37) was not started.

## Files

All files are new. No W1–W18 file and no `lakefile.toml` were touched. No git operation was
run and nothing was deleted.

| module (`lean/LogicUnity/CrossRepo/`) | lines | content |
|---|---|---|
| `Wilken2021Thm336RestSk.lean` | 330 | Def. 3.33 `sk`: truncation facts, `skAt` induction, tracking, rejection, maximality |
| `Wilken2021Thm336RestCase3.lean` | 205 | case 3 at the `tsτ` level (`case3_join_base`) |
| `Wilken2021Thm336RestCase3Lift.lean` | 337 | branch identification for long tails, case-3 shape, `core_case3` |
| `Wilken2021Thm336RestCase4Lex.lean` | 216 | `tsAt_bnd` (no side conditions), `case4_lex` |
| `Wilken2021Thm336RestCase4Zero.lean` | 550 | converse base change, singleton chains, `join_tail`, `core_case4_zero` |
| `Wilken2021Thm336Rest.lean` | 83 | umbrella: `CoreRest42`, `coreRest_of_rest42`, `thm_3_36_full_of_rest42`, corollaries |

## Verification

- `lake build LogicUnity.CrossRepo.Wilken2021Thm336Rest` gave `Build completed successfully (3765 jobs)`.
  - The six new files produce **0 errors and 0 warnings**. This was checked with
    `grep -E "^(warning|error): LogicUnity/CrossRepo/Wilken2021Thm336Rest"`.
- There are **74** `#print axioms` lines, one per public theorem.
  - **73** print exactly `[propext, Classical.choice, Quot.sound]`.
  - `evalLast_mem` prints `[propext, Quot.sound]`, a subset of the allowed triple.
- A grep of the new files finds no `sorry`, `admit`, `axiom`, `native_decide` or `set_option`.

## [Lean] Skimming (`…RestSk`)

- `trunc_split`: `µ = (µ·β)·r` with `1 ≤ r < β`. It gives `β ≤ µ·β ≤ µ < (µ·β)·β` for `β ∈ M`, `β ≤ µ`.
- `skAt_induction`: induction along W15's `skAt`, with measure `arg0`.
- `skAt_tracking`: if `c⌢(α)` is a reference chain, then `c⌢sk_β(α)` is a tracking sequence.
- `skAt_reject`: in the right-to-left scan of Def. 3.20.2.2, every `δ_{j+1}` rejects `β`, since
  `δ_{j+1}·β > µ_{δⱼ}`.
- `skAt_last`: the last two entries `P, L` of `sk` satisfy `L = µ_P·β`, and
  `¬(L ∈ E_{>P} ∧ β ≤ µ_L)`. This is maximality, and it excludes Def. 3.20.2.1.

## [Lean] Case 3 (`…RestCase3`, `…RestCase3Lift`)

- `case3_dvd`: `log β₂ ∣ log x` whenever `tsτ(x)` ends in a truncation `µ_P·β₂`. It uses Lemma
  3.21(2) and the uniqueness of the last split.
- `case3_join_base`: `tsτ(x) = c⌢sk_{β₂}(β₁)` gives `tsτ(x·β₂⋯β_k) = c⌢(β)`.
  - `β₁` accepts the candidate `β₁·β₂ ≤ β ≤ µ_{αₙ}`.
  - The later factors merge as in case 2. By MNF uniqueness the last entry is never an epsilon.
- `ts_main_branch_long`: branch identification when the tail has length `≥ 2`. It generalizes
  W18's `ts_main_branch`, which needed the tail to be a reference chain.
- `case3_shape`: in case 3, `β` is never a root `υ_{j+1}`, because roots are epsilons and
  `β` has `≥ 2` MNF factors. So `τ < β₁ ≤ β < τ^∞`, and `evalBase β₁ = τ`.
- **`core_case3`**: the case-3 component of `CoreRest`.

## [Lean] Case 4 (`…RestCase4Lex`, `…RestCase4Zero`)

- `tsAt_bnd`: every entry of `tsτ(a)` is `≤ a`, and every non-last entry is `< a`. It holds for
  **all** `τ, a`, by induction along Def. 3.20. Then `case4_lex` is positional bookkeeping inside
  `evalBlocks`, done via `p.drop m = dropWhile root p`.
- **`tsBase_step_of_single`**, the converse of W17's `tsBase_step_single`. Let `x ∈ E ∩ (τ,τ^∞)`,
  `y ∈ M ∩ (x, µτ_x]`, and `ts_x(y) = (y)`. Then `tsτ(y) = tsτ(x)⌢(y)`.
  - `x` is a `τ`-localization point of `y` (W16 `muEdgeLoc_holds`). So the `µ`-parent `π` of
    `y` is `≥ x`.
  - If `π > x`, then `π` is an `x`-localization point of `y` with `y ≤ µ^x_π = µτ_π` (W16
    `muBase_between`). Then `ts_x(y)` would have length `≥ 2`.
- `chain_of_single`: along a reference chain whose blocks are singletons,
  `tsτ(αₙ) = (α₁,…,αₙ)`.
- `single_of_blocks` reads those blocks off W15's `evalBlocks`.
- `join_tail` and `case4_join` merge `β₂,…,β_k`. Def. 3.20.2.1 at `β₁` is excluded *exactly*
  by `¬EvalC3`.
- **`core_case4_zero`**: all sub-cases are covered.
  - `α = ()`: `β = τ`, `β = υ_{λ+1}`, `β₁ ≤ τ < β` (then `β < τ^ω`), and `β₁ > τ`.
  - `α = (υ_{λ+1},…,υ_{λ+m})`: this includes `β = υ_{λ+m+1}`.
  - `α` ends in a reference chain.

## [Lean] Umbrella (`Wilken2021Thm336Rest`)

- `coreRest_of_rest42`: `CoreRest42` at a node gives `CoreRest` there.
- `thm_3_36_full_of_rest42`: all of 3.36 from `CoreRest42`.
- `thm_3_36_2_snoc_case3`: unconditional propagation of 3.36(2) and termination through case 3.
- `thm_3_36_2_case4_zero`: unconditional 3.36(2) at every fixed point of `o`.
- `thm_3_36_1_lift_case3`: unconditional 3.36(1) along case-3 lifts.

## [open] `CoreRest42`: Thm. 3.20 case 4.2

Notation: `n₀ > 0` is the pivot, `γ = γ_{n₀,m_{n₀}-1}`, and
`mts_γ(β₁) = (γ₁=γ, γ₂, …, γ_m, β₁)`.

Observed at the [paper] level and not yet in Lean:
- `γ < β₁` always holds, so Def. 3.34 always takes its `mts` branch:
  `h = α↾_{n₀-1}⌢(γ₁,…,γ_{m-1})⌢sk_{β₁}(γ_m)`.

Three pieces are missing:

1. **[open] Reachability (Lemma 3.8 of [59]).** `mts_γ(β₁)` must be a genuine µ-covering.
   Planned route, using only tools already in Lean:
   - `ts_γ(β₁) = (α_{n₀},…,αₙ,β₁)`. W17's `tsBase_step_single` gives `ts_γ(α_{n₀}) = (α_{n₀})`
     from the pivot block. Then `tsBase_step_of_single` applies in base `γ`, along the
     singleton blocks after `n₀`.
   - `muEdgeLoc_holds` in base `γ` turns that into a `CovPath` from `γ` to `β₁`.
   - `mts_shortest` then makes `mts` itself a `CovPath`.
   - For a final-block pivot, `ts_γ(β₁) = (β₁)` directly.
2. **[open] TS-membership.** This should follow from piece 1.
   - Interior localization points are epsilons (`eps_of_argD_ne_zero`).
   - Each edge satisfies `γ_{i+1} ≤ µ_{γᵢ}`, with `µ` independent of the base by `muBase_between`.
   - `γ ≤ µ_{α_{n₀-1}}` because `γ < α_{n₀}`.
   - Then `skAt_tracking` applies.
3. **[open] Lift.** This is the scan of Def. 3.20.2.2 on `ts(x)⌢β₁`.
   - The `δ`-part rejects: `skAt_reject` with `β := β₁`.
   - `γ₁` accepts, with candidate `ts_γ(β₁)` whose head `α_{n₀} ≤ µ_{α_{n₀-1}}`.
   - Divisibility comes from `case3_dvd`. The later factors come from `join_tail`.
   - **The missing lemma** is the rejection at `γ₂,…,γ_m`, i.e.
     `head ts^{γᵢ}(β₁) > µ_{γ_{i-1}}`. The paper gets it from **Lemma 3.7(3)**: `mts` is the
     *lex-maximal* µ-covering. That lemma is not in Lean. W15/W16 have only length-minimality
     (`mts_shortest`).
   - The sub-case `ts^{γᵢ}(β₁) = (β₁)` already follows from the least-index choice in
     `mts`. The general case seems to need the laminarity of µ-intervals in the localization
     ([7] Lemma 6.5, via [59] Lemma 3.3). The paper calls Lemma 3.7 "immediate"; I did not
     find a short route.

## Notes for W20

- If W20 attacks `CoreRest42`, do pieces 1 and 2 first. They are bookkeeping with the tools
  listed above.
- Then state Lemma 3.7(3) as its own target: every `CovPath t γ b s` satisfies
  `s ≤lex mts t γ b`. Piece 3 follows from it.
- `thm_3_36_full_of_rest42` is the single plug-in point: prove
  `∀ l s, IsLamTS l s → CoreRest42 l s` and pass it in.
