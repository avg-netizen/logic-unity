# CROSS-ROOT: rows of a tape and the Cantor normal form of its rank below ε₀

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-coefficients`. Modules `RoadCrossRootOps{Rows,Coef,LogRun,Inv,CoefFun}`. [Lean] unless marked. Chain cones: the cones of `family T n` for `Jumps T F`; in sections 2 and 4 of `family epsStep i`. Rows count the whole tape, with the two rows of `base`.

## 1. The least number of rows (`OpsRows`, `OpsCoef`)
- **`prefix_least`**, for every `Root P`: a proper prefix `A` of `P` with at least two rows has at most as many rows as any tape reached from `P` whose rank is at least that of `A`. `prefix_floor`: for a tape of the same rank as `A`, seen from any root above.
- **`rows_least`, `rows_met`**: for a term `t < ε_(ω^ω)` every tape of rank `t` in a chain cone has at least `rowsT t` rows, and the literal tape `sumT t` is in every chain cone, has this rank and exactly `rowsT t` rows. `rowsT` is a program: 2, and for each term `ω^e` of the sum `1 + |pTape e|`. This extends `family_least` (powers of ω) to all ranks below ε_(ω^ω).
- Below ε₀, for a notation `o` in normal form: `leastN o` (`leastN_le`, `leastN_met`). `mc o`: largest coefficient at any depth; `hgt o`: height (`hgt 0 = 0`, else 1 + height of the first exponent); `terms o`: number of terms with multiplicity.
- **`coef_rows`**: a tape `P` of a chain cone with rank `o` satisfies `mc o + 2 ≤ |P|`, `hgt o + 2 ≤ |P|`, `mc o + hgt o + 1 ≤ |P|`, `terms o + 2 ≤ |P|`. The bound holds for the whole cone, not only for canonical tapes.
- Attained: `coef_sharp` (numbers `k > 0`), `hgt_sharp` (towers; the bound for the sum is then attained too, since their coefficients are 1).
- **The cone is needed, `rows_out`**: for every `k` a stable tape of `OrdK` with `k+3` rows and rank `2^k`. `out_cone`: for `k ≥ 2` it is in no chain cone. So on `OrdK` no bound better than exponential is possible; none is proved.

## 2. Runs with index log x, no constant (`OpsLogRun`)
- **`coef_entry`**: `v < y`, `y < ε₀` a limit, all coefficients of `v` at most `i`: then `v < y[i]` in mathlib's sequence. `odown_coef`: so the descent with index `k ≥ mc v` passes through `v`.
- **`run_log_all`**: `P` in a chain cone, rank `x`, `0 < x < ε₀`, `e = log x`, every `k`, `m = max k |P|`, `run = runK 1 1 P k` (the counter at the end, not the number of steps), `F = fast`:
  `F_e k ≤ run`, `2^(run+4) ≤ F_(3+e)^(|P|-2) (2^(m²+3m+4))` (iterate), `2^(run+4) ≤ F_(3+e+1) (2^(m²+3m+4))`.
- **`run_log_inf`**: for `e ≥ ω` the index is `e` instead of `3+e`, also in the iterate. The `K` of `run_log` is not needed at all: `|P|` is already larger than what the coefficients ask for. `run_log_mathlib`: with mathlib's `fastGrowing`, `e ≥ ω`.
- For finite `e` the upper index is `3+e`. It can be lowered: `run_index`, `run_index_all` in `OpsIndex` (`../run-index/NOTE.md`, 194af89).

## 3. From names and tapes to notations (`OpsInv`)
- **`CNam.noteN : CNam → Option NONote`**, a program: the parts of the name, the exponent of each read from its first digit block (`readName`), added up. **`noteN_iff`**: `noteN u = some f` exactly if `f.repr = u.ord`; `noteN_none`: `none` exactly from ε₀ on. **`noteN_ofN`, `ofN_noteN`**: inverse to `ofN`. `noteIso_symm`: this is the inverse of `noteIso`.
- **`below0 u`**: the test "below ε₀", one comparison with the name of ε₀ (`below0_iff`).
- **`noteK P p`, `smallK P p`** for `p : OrdK P` (`p` is not used in the run): `noteK_iff`: `some f` exactly if `f` is the rank; `noteK_none`; `smallK_iff`. `noteK_rows`: section 1 for the answer of the program.
- The older `Calc.toNote` (`CantorCut`) does this for the names `ℕ × ℕ` by a search through all pure tapes.

## 4. Computed thresholds (`OpsCoefFun`)
- **`hardy_lt_coef`, `slow_lt_coef`, `fast_lt_coef`**: `v < u < ε₀`: the function of `u` is larger at every `n ≥ mc v` (`fast`: and `n ≥ 1`). The older `hardy_lt`, `fast_lt`, `slow_lt` only state that some threshold exists.
- **`run_lt_rows`**: tapes `P`, `Q` in chain cones, rank `P` < rank `Q` < ε₀: at every `n ≥ |P| - 2` the run with only rule 3 counted, `slowT` and (`n ≥ 1`) `fastT` are larger for `Q`.
- **`tower_rows`**: for rank below ε₀ and `n ≥ |P| - 2` the three functions of `P` are at most those of the tower `tt (|P| - 1)`. A bound of `G` by the rows, in this case.

## 5. My earlier theorems: what holds for a simple reason
Read: the statements of the main theorems of fund-seq, tape-hardy, slow-growing, fast-compare. No statement with hypotheses that contradict each other was found; every rank below the height has a tape in a chain cone (`tapeC_cone`), and at every rank below ε₀ there is one in every chain cone (`leastN_met`). Points to know:
- **`slow_rows_ex`** (slow-growing): true for any function of tapes, since there are finitely many valid tapes of each length. It says nothing special about `slowT`. The same holds for `stretch_bound`; in `run_upper_ex` the content is the passage to the run, not the `σ`.
- **`run_log`** (fast-compare): its second half says nothing for `max k |P| < K`, with `K` unknown. Replaced by `run_log_inf`.
- **`bachmann`** (fund-seq) is written for all `u`, but for `u = 0` and successors no `v` lies between `u[n]` and `u`; the content is at limits. `fs_lt` and `fs_mono` at successors say `u < u+1` and that a constant is monotone.
- **`rows_not_rank`** (slow-growing), **`full_not_rank`** (tape-hardy): the two tapes differ by a step of rule 5, which keeps the rank. For two limit tapes of one cone the statements are false: `limit_unique`.
- **`fs_mulW_iff`** contains the case `u = 0`, where both sides are 0.
- `mf`, `T0`, `fN`, `mcO`, `tmO` have the value of the notation 0 from ε₀ on, `ofN` skips exponents not in normal form. The theorems used have the hypothesis `< ε₀` or `NF`.

## Runs [Computation]
- `scratch/d1.py` on the tapes of fast-compare: 1244 limit tapes and calls with ranks below ε₀. The formula for `rowsT` was a lower bound on all and equal to the number of rows on 1214; then it was proved.
- `scratch/TestRows.lean`: the Lean programs on the 1225 different pairs (rows, rank): lower bound 1225, equality 1195, all bounds of `coef_rows` 1225; equality for the coefficient 2, height 2, sum 11.
- `scratch/TestEval.lean` (220 s): `noteN` of 0, 1, and of `ofN` of 3, ω, `ω^ω·2+ω+3` gives these notations, and `none` for the name of ε₀. The programs are slow.

## Not covered
- A bound on `OrdK` outside the cones. Coefficients for ranks from ε₀ on (there only `rows_least`, below ε_(ω^ω)).
- Lower index than `3+e` for finite `e`; `run_lt_rows` when other rules count too.
- Nothing is said about provability.

## Checks
`build.sh`: 6433 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit `scratch/AuditMain.lean` with `RoadCrossRootMain`: 113 declarations, all with at most propext, Classical.choice, Quot.sound; 8 use none. No `sorry`, no `native_decide`.
