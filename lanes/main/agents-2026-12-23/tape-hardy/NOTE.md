# CROSS-ROOT: Hardy functions on tapes over any root, and how long a tape runs

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-tape-hardy`. Modules `RoadCrossRootOps{Sys,Run,ConeRun,RunName}`. [Lean] unless marked. `Root P`: valid, stable, no deletion below, ranked; every tape in the cone of a root is again a root.

## The way of counting
The run of a tape with counter `k` (`rstep t d`): rule 1 (two rows) stops; rule 3 raises `k` by 1; rule 4 takes call `k` and raises `k` by `d`; rules 2 and 5 raise `k` by `t`. `runK t d P n` is the counter at the end, `stepsK t d P n` the number of steps, for the start `k = n`.
- **Only rule 3 raises `k` (`t = d = 0`): an equation.** The counter ends exactly at the Hardy function of the rank. This is the cleanest statement.
- **Rules 3 and 4 raise `k` (`t = 0, d = 1`): not an equation, but close bounds.** `H n ≤ run < H (n+1)`.
- **Every step raises `k` (`t = d = 1`), the process as posed.** The counter ends at `n +` number of steps (`run_full`), and this is `≥ H n`. The value is not a function of the rank (`full_not_rank`), so no equation with a function of the rank is possible. No upper bound is proved.

## Systems of sequences, ordinals only (`OpsSys`)
- `FSys D s`: for all limits in the initial segment `D`: below, strictly increasing, cofinal, Bachmann. `hO d s x`: Hardy function with `d` added at limits; `fO s x`: fast-growing.
- From `FSys D s` and `x ∈ D`: **`hO_strict`**, **`fO_strict`**, **`hO_lt`**, **`fO_lt`**, and **`hO_bounds`**: `H n ≤ H^d n`, `H^d n + d ≤ H (n+d)`.

## Runs of any ranked tape (`OpsRun`)
- **`run_ends`**: only `HasRankRaw P x` is used. `run_base`: a valid tape ends at `base`.
- **`run_sum`**: `run (U+D) = run U ∘ run D` for the literal isolated sum (`U` valid, stable, ranked; `D` isolated, valid, ranked), all `t`, `d`, without a condition on absorption. **`run_pointer`**: the ω-pointer of `D` runs `D` `2^(k+1)` times from `k+d`.
- Exact runs for all `k`, `t`, `d`: rank 1 `k+1`; 2 `k+2`; ω `k+d+2^(k+1)`; ω+1 `k+1+d+2^(k+2)`; ω·2 (`run_tapWW`); ω² (`run_tapW2`: `2^(k+1)` times `m ↦ m+d+2^(m+1)` from `k+d`). **`steps_small`**: from `k = 0`, every step counted: 1, 2, 3, 6, 20, 135. The tapes are `stem`, `tTwo`, `tapW`, `tapW1`, `tapWW`, `tapW2`, literal sums and ω-pointers (ranks: `small_ranks`).

## Cones of any root (`OpsConeRun`)
- `coneSeq R x n`: rank of call `n` of the limit tape of rank `x` in the cone. **`cone_system`**: for `Root R` of rank `ρ`, `FSys {x | x ≤ ρ} (coneSeq R)`.
- `seqT P n`: the program on tapes, without names. `seqT_limit`, `seqT_succ`; **`seqT_same`**: tapes of one cone with the same limit rank give the same tape.
- **`run_hardy`** (`P` in the cone, `t = 0`): `runK 0 d P n = hO d (coneSeq R) x n`. **`run_between`**, `run_low`.
- **`run_strict`**: for all `t`, `d`, strictly increasing in the counter. `run_prefix`: at least as long as each prefix. **`run_lt`** (`t = 0`): in one cone, larger rank, larger from some counter on.
- `fastT`: total program on ranked tapes; **`fastT_eq`**, `fastT_strict`, `fastT_lt`.

## Chain roots and the BO root (`OpsRunName`)
- Chain roots: `coneSeq_fs`, `hardy_hO`, `fast_fO`; on tapes `seqT_fs`, **`run_name`** (`runK 0 0 P n = hardy u n` for `P` in a chain cone with rank `u`), `run_name_between`, `steps_name`, `fastT_name`, `run_tapeC`.
- **`full_not_rank`**: two tapes of a chain cone, both of rank ω^ω, with different numbers of all steps at every `n` (one has an extra call of rule 5). `run_ww`: with only rule 3 counted both end at 10 from `k = 0`.
- **BO root**: the library has `BOPath.bo : Root Named.bo` and `rank_bo : HasRankRaw Named.bo DotBuchholzReference.O`. So the ranks in its cone are exactly the ordinals `≤ DotBuchholzReference.O` (`bo_ranks`), and `bo_system`, `bo_runs`, `bo_steps` are the results above for them. Nothing further about that ordinal is claimed.

## Runs [Computation]
`scratch/T1.lean` steps the tapes literally: 1, 2, 3, 6, 20, 135 from `k = 0`, and 14 and 15 steps for the two tapes of rank ω^ω with only rule 3 counted. They agree with the theorems.

## Not covered
- An upper bound for the number of all steps (since 9cf16e6: `../slow-growing/NOTE.md`); `run_lt` for `t = 1`.
- `hO_lt`, `run_lt`, `fastT_lt`: the bound exists, no program for it.
- Agreement between cones of unrelated roots. Provability of totality is not discussed.

## Checks
`build.sh`: 6319 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit `scratch/AuditMain.lean` with `RoadCrossRootMain`: 124 declarations, all with at most propext, Classical.choice, Quot.sound; 6 use none. No `sorry`, no `native_decide`.
