# CROSS-ROOT: the exact index of runs at finite exponents, and the longest run for a number of rows

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-run-index`. Modules `RoadCrossRootOps{RowNorm,Index,Longest}`. [Lean] unless marked. `P` is a tape of a chain cone (`Reaches (family epsStep i) P`), `run` the final counter from `k` (the start `k` included; not the number of steps) when every step counts (`runK 1 1`), `run0` when only rule 3 counts (`runK 0 0`), `m = max k |P|`, `S(m) = m²+3m`, `F` = `fast`, `H` = `hardy` on canonical names.

## 1. The index at finite exponents (`OpsIndex`)
The index is `e+1`, not `e` and not `3+e`. For rank `ω^e`:
- **`CNam.run_index`**, `e ≥ 1`, all `P`, all `k`: `run ≤ F_(e+1)^[6] (m)` (six iterates).
- **`CNam.run_index_low`**: `F_(e+1) k ≤ run0 ≤ run` for `e ≥ 2`, all `k`; the bound from below holds for every rank `x` with `log x = e`. For `e = 1`: `k + 2^(k+1) ≤ run0`; here `F_2 k = 2^(k+1)(k+1) - 1` itself is larger for `k ≥ 1` (7 against 5 at `k = 1`), so the index `e+1` is not claimed from below at `e = 1`.
- `CNam.run_index_sharp`, `e ≥ 2`: `F_e^[q] k < run0` for `k ≥ q`, so no fixed number of iterates of `F_e` is enough.
- **`CNam.run_index_all`**: every rank `x < ω^(e+1)`, `e ≥ 1`: `run ≤ F_(e+1)^[4|P|] (m)` and `run ≤ F_(e+2) (4m)`.
- `run_chainN`: the literal tapes of rank `ω^e` run exactly by `G_0 k = k+1`, `G_(e+1) k = G_e^[2^(k+1)] (k+d)`, for every way of counting.

**Which part of the 3 is real.** One. It comes from the `2^(k+1)` copies of a call: the same recursion with `k+1` copies and `d = 0` is the definition of `F_e` (index `e`). It is there already when only rule 3 counts, so counting more steps does not change the index. The other two came from the proof of `run_log_all`: it charged an exponential to every step, also to a drop (one index), and it compared that step with `F_3` where `F_2` is enough (one index). `run_fin` charges once for each call: between two calls there are at most as many drops as rows, each after a stretch of at most quadratic length, together at most `F_2 (F_2 m)` (`toCall_FF`). For `e ≥ ω` nothing changes, `1+e = e`.

[Computation] `scratch/r2.py`, output `r2.out`, literal tapes. e = 1, k = 0..4: `d=0`: 2, 5, 10, 19, 36; `d=1`: 3, 6, 11, 20, 37; `k+1` copies: 1, 3, 5, 7, 9 = `F_1`; `F_2`: 1, 7, 23, 63, 159. e = 2: `d=0`: 10 at k = 0; `d=1`: 135 at k = 0; `k+1` copies: 1, 7, 23, 63, 159 = `F_2`. From k = 1 on (e = 2), and at e = 3 already for k = 0, the values with `2^(k+1)` copies exceed 2^2000.

## 2. The number of rows as a norm (`OpsRowNorm`)
No bound on the rank here.
- **`prefix_max`**: `A` a prefix of a tape `W` of a cone of any `Root`: among the tapes of the cone with rank below `W` and at most `|A|` rows none has a rank above `A`.
- `call_rows_ge`: call `k` of a limit tape of a chain cone has at least `k+3` rows. **`rows_entry`**, `CNam.fs_rows`: a tape with at most `k+2` rows and rank below a limit `w` has rank below `w[k]`.
- **`CNam.down_rows`**: so the descent with index `k` passes through the rank of every tape with at most `k+2` rows. **`CNam.run_lt_all`**: `run_lt_rows` (functions ordered as the ranks for `n ≥ |P|-2`) holds for all ranks of the chain cones, not only below ε₀.

## 3. The longest run for `L` rows (`OpsLongest`)
`longest t d ρ L k`: the largest final counter from `k` over all tapes of all chain cones with at most `L` rows and rank below `ρ`; `longest_max`: attained. `TopRows ρ L M`: `M` is the largest rank of such a tape.
- **`top_eps0`**: for `ρ = ε₀`, `L ≥ 3`: `M` is the tower `tt (L-2)` (`tt 1 = 1`, `tt 2 = ω`), one less than the bound `tt (L-1)` of `tower_rows`.
- **`CNam.longest_tower`**, `L = n+3`, all `k`: `F_(tt n) k ≤ longest 1 1`, and for `L ≥ 5`: `2^(longest+4) ≤ F_(tt n) (2^(S(max k L)+4))`. The same tower, of height `L-3`, on both sides. So `k` may be fixed or equal to `L`.
- **`CNam.longest_name`**, any `ρ`: if only rule 3 counts, `longest 0 0 = H_M k` for `k ≥ L-2`. `longest_fast`: the largest `fastT` is `F_M`. `longest_small`: `k+1` for 3 rows (k ≥ 1), `k+2^(k+1)` for 4 rows (k ≥ 2).
- **`CNam.longest_all`**, any `ρ` with `M ≥ ω`, all `k`: `H_M k ≤ longest 1 1` and `longest 1 1 + 4 ≤ F_M (S(max k L)+4)`.
- **`top_low`**, `longest_low`: for `ρ = ε_(ω^ω)`, `L = m+8`: `M = ε_(ω^m)`, with the two statements above.
- `top_all`: without a bound on the rank, `M` is the rank of the first `L` rows of a chain root.

[Computation] `scratch/r1.py` lists all tapes of the chain cones with at most 7 rows, by closing the prefixes of the roots 0..3 under the calls (the same list for one, two and four roots): 1, 1, 2, 5, 11, 31 tapes with 2, …, 7 rows. Ranks by the tape tool (`batch-r.out`). Every step counted, rank below ε₀: `R(2) = k`, `R(3) = k+1`, `R(4) = k+1+2^(k+1)`: 3, 6, 11, 20, … For 5 rows there are two tapes of rank ω^ω; the longer run is not that of the tower tape but that of `B B R N3 K4`, which first makes one copy step and then is the tower tape at `k+1`: `R(5) = G_e (k+2)` with `e = 2^(k+2)` copies, `d = 1` (by `run_chainN`); at `k = 0` this is `G_4 (2)`, no longer a number one can write. So when every step counts the tower tape need not be the longest one. The largest ranks below `ε_(ω^ω)` by terms (`EvT.lean`): 0, 1, ω, ω^ω, ε₀, ω^ω^(ε₀+1), ε₁, ε_ω for 2, …, 9 rows; from 8 rows on this is `top_low`. **Correction (23 December, `row-count`)**: this listing left out names whose exponents have more rows than the bound, so its counts 22, 52, 119 for 7, 8, 9 rows, which I reported from it, are wrong; right are 23, 56, 134 (`values_ew`). The largest rank with 7 rows is ω^ω^(ε₀·2), not ω^ω^(ε₀+1).

## Not covered
- For ranks from ε₀ on the bound from below is in terms of `H_M`, not of `F_M`. `F_u ≤ H_(ω^u)` is proved below ε₀ only; above it needs ω^x at epsilon numbers, which is out of scope.
- `longest 0 0 = H_M k` for `k < L-2`. The two-sided bounds with every step counted hold for all `k`.
- The exact maximum when every step counts, for `L ≥ 4`: the values for 4 and 5 rows rest on the list, not on a Lean proof.
- 6 and 7 rows below `ε_(ω^ω)`: computed only. The rank in `top_all` has no name here.
- The numbers 6 and `4|P|` of iterates are not claimed to be least.
- Tapes outside the chain cones, `OrdK` in general, and every statement about provability.

## Checks
`build.sh`: 6435 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit (`scratch/AuditMain.lean`, together with `RoadCrossRootMain`): 97 declarations, all with at most propext, Classical.choice, Quot.sound; 4 use none. No `sorry`, no `native_decide`.
