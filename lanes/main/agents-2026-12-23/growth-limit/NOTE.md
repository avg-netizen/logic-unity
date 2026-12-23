# Up to which rank the number of names grows exponentially

New modules `RoadCrossRootOpsEdge{Law,Step,Count,Main}`; nothing else was changed, except one line in `../run-index/NOTE.md` (correction of 22, 52, 119).
`numU θ k`: the number of names `u` below `θ` with `rowsC u = k`, that is, of the ordinals below `θ` and below the height whose shortest tape **in the chain cones** has `k` rows (module `OpsGrowCount`; finite by `numU_fin`). `C = coreBound`, the rank of `B B R N3 K4 F5 K6 N6`. `pairR b`: the tape `B B R N3 K4` with `b` pairs `F5`, `K`.

**Answer: the least rank `ρ` is `C`.** The two bounds meet.

## Theorems [Lean]

- **`growth_iff`**: for every ordinal `θ`: `numU θ` has a bound `a^k` for all `k` if and only if `θ < C`. **`growth_least`**: `C` is the least `θ` without such a bound.
- **`growth_gap`**: for every `θ`: either there is such a bound, or `k^k ≤ (numU θ k)^2604` for all `k ≥ 217·868²`; and always `numU θ k ≤ k^(2k)`. So no rank has a rate between exponential and `k^(ck)`.
- **`pair_count`**: `numU x k ≤ (b+9)^(2k)` for the rank `x` of `pairR b`. `pair_low`, `pair_cover`: these ranks are below `C` and cofinal in it. `seed_calls`: call `n` of the tape of `C` is `pairR (2^(n+1))`.
- **`labels_le`**: below the rank of `pairR b`, for each tape and each `z`, at most `b+1` labels `t` are possible in a next row `S t z`.
- `zeta_count`: `numU ζ_0 k ≤ 10^(2k)`, `ζ_0` the first fixed point of `ε` (`zeta_low`: `ζ_0` is at most the rank of `pairR 1`).
- `no_common`: no single `a` serves all `θ < C`.
- `fast_core`, `low_core`, `many_core`: at `C`: above every `a^k` from some `k` on; `k^k ≤ (numU C k)^2604`; `s^(s²) ≤ numU C (217s²)`.

## The four points of the task

1. **Upper bound.** The ranks of the `setup` tapes are not computed, but all are below `C` (`low_of_start`: every tape of a chain cone that begins with `B B R N3 K4 F5 K6 F5` and can be extended). Fewer heads are not enough: with a bounded number of labels the growth is exponential.
2. **Lower bound.** Only the label `t` of a row `S t z` has a number of choices that can grow without bound. The references `z` of `N`, `K`, `F`, `S` may be far back, but a reference to `z` closes all rows after `z` for later references, so over the whole tape they cost a factor per row. No blocks and no terms were used, only the raw steps.
3. `ρ = C`.
4. No (`growth_gap`).

## Proof

`CoreL W g n` (`OpsEdgeLaw`) is a list of laws on a tape, given by the shapes of its rows. The main ones: the pairs `F t`, `K` of a head `t` stand directly after it; after a pair the next row refers to `t` or earlier; the label of `S t z` is an ancestor of the first label that `z` allows; level of a head plus number of its pairs is at most `W`.
**`CoreL.cop`**: a copy of rows, as rules 4 and 5 make it, keeps the laws. The level goes up only at a row `V`, and there the new head has one pair less. **`TameL.reach`**: so every tape reached from `pairR b` satisfies them with `W = b+1` (`pair_core`).
`tame_count`: such a tape with `n` rows is determined by a list of at most `2n` numbers below `W+7` (`codeL`, `code_inj`), so there are at most `(W+8)^(2n)`.
The name of a rank below that of `pairR b` has its least tape in the cone of `pairR b` (`cone_chain`).

## Not covered

- The ranks of `pairR b` as terms, `b ≥ 1`; only `ζ_0 ≤` rank of `pairR 1`, and `< C`.
- The best base below a given `θ < C`; `(b+9)²` is not sharp. Whether the bases must grow for `k → ∞` alone (`no_common` allows single `k`).
- Whether `b+1` labels do occur below the rank of `pairR b`. The exponent `1/2604` is not sharp.

## Computation

`scratch/inv2.cpp`, `rinv2.cpp`: the laws were checked before the proof on walks from `pairR 1` to `pairR 6` (tapes cut to 13, 25, 40 or 70 rows, 200000 steps for each random walk, more for 13 rows): no violation. The walks were cut off, so this was no proof; the proof is in Lean.
`walkc` with the start `pairR b`: names with 3, …, 16 rows below the rank of `pairR 1`: 1, 2, 4, 10, 25, 68, 186, 526, 1500, 4345, 12693, 37455, 111345, 333477.

Build: `scratch/build-summary.log` (6452 jobs, EXIT 0; audit: 207 declarations, only the three standard axioms). No `sorry`, no `native_decide`.
