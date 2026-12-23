# CROSS-ROOT: the number of rows as a norm on all names

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-row-norm`. Modules `RoadCrossRootOps{Norm,NormStep,NormLaw,NormLt,NormFin}`. [Lean] unless marked. All statements are about names `u` (`CNam`), that is all ranks below the height, with no other bound on the rank. "Tape" means a tape of a chain cone: `Reaches (family epsStep i) P` for some `i`.

## 1. The function N = `rowsC` (`OpsNorm`)
- **`rowsC_least`**: `rowsC u` is the least number of rows of a tape of rank `u`; **`leastT u`** attains it (`leastT_rank`). Both are programs: follow the calls of rules 2 and 5 from the canonical tape of `u+1` until rule 3 applies, then drop the last row. Below `ε_(ω^ω)` it is `rowsT` of the term (`rowsC_term`).
- **Which tapes.** `rowsC_prefix`: every proper prefix (at least two rows) of a tape has the least number of rows for its rank. `leastT_unique`: `leastT u` is the only such prefix of rank `u`. Other tapes can have as many rows: `omW_two`, for `ω^ω` the tape `leastT` and the limit tape `wwT`, both 5 rows.
- **No dependence on the root.** `rowsC_cone`: every chain cone with a tape of rank `u` has one with `rowsC u` rows.

## 2. The conditions of a norm (`OpsNormLaw`, `OpsNormFin`)
- **Finitely many**: `names_fin`. `names_card`: exactly `k` rows have at most `rowBound k = ∏_{i=4..k} (2+3(i-3)+(i-3)(i-4)/2)` names: 1, 1, 5, 45, 630, … for k = 2, 3, 4, 5, 6. This is far from sharp: the known numbers are 1, 1, 2, 4, 10 (names below `ε_(ω^ω)`, [computation] of `run-index`). `names_least`: at least one for every `k ≥ 2`. `rowsC_top`: the largest name with at most `k` rows is the rank of the first `k` rows of a chain root.
- **Sums**: `N(u+v) + 2 = N(u) + N(v)` if no part of `u` is smaller than the first part of `v` (`rowsC_add`); in general with `keepC u v` for `u` (`rowsC_add_all`), so always `≤` (`rowsC_add_le`). `rowsC_parts`: `N(u) - 2` is the sum of `N(p) - 2` over the parts. `N(0) = 2`, `N(u+1) = N(u)+1`, `N(k) = k+2`.
- **Times ω**: **`rowsC_mulW`**: `N(u·ω) = N(p) + 1`, `p` the first part of `u ≠ 0`. `mulW_unique`: a rank `p·ω`, `p` a power of ω, has exactly one tape. It rests on `copy_last` (`OpsNormStep`): the result of rule 5 never ends with the row `(0,1,2,3,·,·)/3`.
- **The sequence**: **`rowsC_fs`**: `N(u[n]) = z - 1 + 2^(n+1)·(m-z)`, `m` the number of rows of the limit tape of `u`, `z` the reference of its last row, `3 ≤ z < m`. So `N(u) + 2^(n+1) - 2 ≤ N(u[n])` (`fs_low_add`), `N(u) ≤ N(u[n])` (`fs_ge`), and from above with `N(u) ≤ m ≤ N(u) + N(u)²` (`fs_high`). `N(u)` alone does not give `N(u[n])`: `not_by_norm`, `ω²` and `ω^ω` both have 5 rows, `ω²[n]` has `2^(n+2)+2` and `ω^ω[n]` has `2^(n+1)+3`.
- **The main condition holds with an exponential bound**: **`norm_le`**: `v < u` and `N(v) ≤ 2^(n+1)+2` give `v ≤ u[n]`. **`norm_sharp`**: no larger number does it for all `u`, `v` (`u = ω`). The form `N(v) ≤ n+2` is a special case. `norm_le_add`: for a limit `u`, `N(v) ≤ N(u) + 2^(n+1) - 2` is enough.

## 3. Explicit starting points (`OpsNormLt`)
- **`lt_norm`**: `v < u` and `N(v) ≤ 2^(n+1)+1` give `H_v(n) < H_u(n)`, `G_v(n) < G_u(n)`, and for `n ≥ 1` also `F_v(n) < F_u(n)`. **`lt_log`**: so all three from `n = log₂ N(v)` on (rounded down; this is at least 1). `lt_rows`: the form with `n ≥ N(v)-2`. The start does not depend on `u`.
- **Sharp**: `hardy_sharp`, `slow_sharp`, `fast_sharp` (`n ≥ 1`): for each `n`, `2^(n+1)+1` is the largest bound on `N(v)` that is enough for all `v < u`.
- **At 0**: `fast_at_zero`: `F_u(0) = 1` for all `u`. **A start is needed**: `no_start`: for each `n` there is `v < ω` with `H_ω(n) < H_v(n)`, `G_ω(n) < G_v(n)`, `F_ω(n) ≤ F_v(n)`.
- `run_lt_norm`: the same for tapes, with the number of rows of the smaller tape. `longest_norm`: `longest_name` of `run-index` holds for `L ≤ 2^(k+1)+2`, not only `L ≤ k+2`, and so does the upper bound in `longest_fast` (that `F_M` is attained is not part of `longest_norm`).

## 4. The sequences by the norm
- **`rowsC_max`**: `u[n]` is the largest name below `u` with at most `N(u[n])` rows. **`fs_by_norm`**: so it is the largest one with `N ≤ z-1+2^(n+1)·(m-z)`, for two numbers `z < m` that depend on `u` only. `fs_double`: `N(u[n+1]) = 2N(u[n]) + 1 - z`.
- **Not up to a shift**: `no_shift`: for `ω` no bound `n+c` gives `ω[n]`. By `not_by_norm` the bound is not a function of `N(u)` and `n` either.
- `rowsC_cut`: for every `k` the largest name below a limit `u` with at most `k` rows is the rank of the first `k` rows of any call with at least `k` rows. So `u[n]` is a subsequence of the sequence that the norm alone defines.

[Computation] `scratch/EvC.lean` runs `rowsC` in the interpreter: 0, 1, ω, ω+1, ω², ω·2, ω³, ω^ω, ω^ω+1 have 2, 3, 4, 5, 5, 6, 6, 5, 6 rows, as the laws say. A longer list with limit tapes did not end in 100 s.

## Not covered
- A sharp bound on the number of names with `k` rows, or any bound of the form `c^k`.
- `z` and `m` from the name without its limit tape. The bound `m ≤ N(u) + N(u)²` is not claimed to be sharp.
- The bound `N(v) ≤ 2^(n+1)+1` of `lt_norm` is the best one that depends on `N(v)` only. The start `log₂ N(v)` of `lt_log` is not always the least that `lt_norm` gives: for `N(v) = 2^j` and `2^j + 1`, `j ≥ 1`, already `j-1` is enough (for `F` if `j ≥ 2`). For a single pair `v < u` the first argument can be smaller still.
- `u[n]` at epsilon numbers in closed form (lane `eps-seq`), `fast` against `hardy` there, tapes outside the chain cones, and every statement about provability.

## Checks
`build.sh`: 6440 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit (`scratch/AuditMain.lean`, together with `RoadCrossRootMain`): 110 declarations, 7 without axioms, the others with at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
