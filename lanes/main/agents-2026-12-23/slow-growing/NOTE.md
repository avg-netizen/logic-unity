# CROSS-ROOT: slow-growing functions, rows of the calls, and an upper bound for all steps of a run

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-slow-growing`. Modules `RoadCrossRootOps{Slow,SlowName,Upper,Stretch,ChainRun,SlowEx}`. [Lean] unless marked. `Root P`: valid, stable, no deletion below, ranked; every tape in the cone of a root is again a root. Chain cones: the cones of `family epsStep i`.

## 1. Slow-growing functions
`G_0 n = 0`, `G_(x+1) n = G_x n + 1`, `G_x n = G_(x[n]) n` at limits; `n` never changes.
- **Along any system `FSys D s`, `x ∈ D` (`OpsSlow`)**: `gO`. `gO_mono`: monotone in `n`. **`gO_strict`**: strictly for `x ≥ ω`; `gO_nat`: constant below ω. **`gO_lt`**: for `v < x` there is `N` with `G_v n < G_x n` for all `n ≥ N` (existence, no program for `N`). `gO_hO`: `G_x n + n ≤ H_x n`.
- **On tapes**: `slowT`, a total program on ranked tapes. **`slowT_eq`**: in the cone of any root it is `gO` of the rank. `slowT_mono`, `slowT_strict`, `slowT_lt`, `slowT_run`.
- **Literal sums**: **`slow_sum`** `G (U+D) = G U + G D` (`U` valid, stable, ranked; `D` isolated, valid, ranked), without a condition on absorption; `slow_copies`; **`slow_pointer`**: the ω-pointer of `D` has `2^(n+1) · G D`.
- **On names (`OpsSlowName`)**: `slow`, a total program; `slow_mono`, `slow_strict`, `slow_lt`, `slow_inj`, `slow_hardy`. **`slow_add`**: `G_(u+v) = G_u + G_v` if every part of `u` is at least the first part of `v`; `slow_add_all`: all sums, with `keepC u v`; `slow_add_le`; **`slow_parts`**: the sum over the parts. **`slow_mulW`**: `G_(p·ω) n = 2^(n+1) G_p n` for indecomposable `p`; `slow_mulW_all`: for every `u ≠ 0` with the first part of `u`. `slow_powW`: `G_(ω^k) n = (2^(n+1))^k`; `slow_omW`: `G_(ω^ω) n = (2^(n+1))^(2^(n+1))`. **`slowT_name`**: on the chain cones both programs agree.

## 2. Rows
- **`slow_prefix`**: for a root `P`, a proper prefix with at least two rows has a smaller value, for every `n`.
- **`rows_le_slow`**: `|P| ≤ G_P n + 2`; **`rows_call`**: `|call n of P| ≤ G_P n + 2`. For every root and every `n`, not only for chain cones.
- `rows_omega`: equality for all `n` for one tape of rank ω, the ω-pointer of a leaf; not for every tape of rank ω (`rows_omega_strict`, eighth audit). `rows_square`: `tapW2` of rank ω², `2·2^(n+1)+2` rows, value `(2^(n+1))²`. **`rows_ww`**: `wwT` of rank ω^ω, with `r = rows - 3` the value is `r^r`.
- **No equation**: `rows_not_value`: two limit tapes of one chain cone, both with value 16 at `n = 1`, whose calls 1 have 10 and 12 rows. `rows_not_rank`: two tapes of one rank in one chain cone, equal values for all `n`, 7 and 8 rows.
- In the other direction only `slow_rows_ex`: some function of rows and `n` bounds the values on all valid ranked tapes. Existence, by finiteness; nothing is computed.

## 3. Upper bound when every step counts
- `hG g s x`: Hardy function in which every step, at successors and limits, applies `g` to the argument. `hG_both`. **`hG_fO`**: if `g n + c ≤ F_3 (n+c)` for all `n` and `c ≥ 4`, then `hG g s x n + c ≤ F_(3+x) (n+c)` for `3+x ∈ D`; for `x ≥ ω`, `3+x = x` (`three_add`).
- `run_stretch`, `call_rows` (call `k` has at most `2^(k+1)(|P|+1) - 2` rows).
- **`run_upper`, any root, relative**: let `σ` be monotone, `m ≤ σ m`, and for every tape `Q` of the cone and `k, |Q| ≤ m` let counter and rows after the stretch of rules 2 and 5 from `Q` be at most `σ m`. Then `runK t d P k ≤ hG g x (σ (max k |P|))`, `g m = σ (2^(m+1)(m+1)+m+d+1)`, all `t`, `d`.
- **`run_upper_ex`**: one such `σ` serves all roots. Existence only (`stretch_bound`: finitely many valid tapes for each number of rows). For general roots no value of `σ` is known here.
- **Chain cones, explicit (`OpsStretch`, `OpsChainRun`)**: **`stretch_chain`**: a stretch on `L` rows has at most `3L/2` steps and ends with at most `L + L²` rows. So a computed bound exists there. Reason: the seven row shapes of `cone_lawful`; each step replaces the last row by a copy of an earlier block, and a cost along the references of the last row falls by the price of the step (`step_cost`, `cost_copy`).
- **`run_chain`** (`t = d = 1`, every rank `x`): `run ≤ hG chainG x (m²+3m)`, `m = max k |P|`, `chainG` explicit.
- **`run_chain_fast`** (`x ≥ ω`): `run + 4 ≤ F_x (m²+3m+4)`, `F_x` the fast-growing function of the same rank (`fastT P`). `steps_chain`: the number of steps. **`run_chain_name`**: `H_u k ≤ run` and `run + 4 ≤ F_u (m²+3m+4)`.

## Runs [Computation]
`scratch/w3.py` (Python port `bp.py` of `RawBLP` from `transient-chains`, chain roots in `cone.py`): 157 tapes of the cone of `family epsStep 0` with at most 14 rows; the two stretch bounds held on all, the largest ratio steps/rows was 0.8, the largest rows/L² was 0.33. On the 37 tapes where `G(0)` was computed, `rows ≤ G+2` held. `scratch/w1.py`, prefixes and calls from three roots: 13 steps at 13 rows and 16 at 16 rows, so the bound `3L/2` is not far off; it is not shown to be attained. `scratch/T1.lean`: `slowT` gives 4, 256 at ω^ω and 64 at ω², as the theorems say.

## Not covered
- **The gap between `H_x` and `F_x`** in the chain cones. A bound by a Hardy function of an explicit ordinal such as `ω³·x` was not proved: it needs the sequences of such products on all names.
- A computed `σ` for roots outside the chain cones, and a computed bound of `G` by rows.
- `run_chain_fast` for `x < ω` needs `3+x`; there `run_chain` applies.
- No program for the `N` in `gO_lt`, `slow_lt`, `slowT_lt`. `G_(ω^a)` for general exponents `a`.

## Checks
`build.sh`: 6359 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit `scratch/AuditMain.lean` with `RoadCrossRootMain`: 133 declarations, all with at most propext, Classical.choice, Quot.sound; 1 uses none. No `sorry`, no `native_decide`. `did_F`, …, `did_KF` in `OpsStretch` follow the proofs of `step_F`, …, `step_KF` in `RoadCrossRootFastMove` with a stronger conclusion.
