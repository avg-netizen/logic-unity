# CROSS-ROOT: how many names have k rows

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-row-count`. Modules `RoadCrossRootOpsGrow{Step,Cone,Setup,Fast,Multi,Term,Count,Value,Rate,Part}`. [Lean] unless marked. `N(u) = rowsC u` is the least number of rows of a tape of rank `u` in the chain cones (`row-norm`). `numC k`: the number of names with `N(u) = k`. `numU θ k`: the number of those below `θ`.

## 1. All ranks below the height (`OpsGrowStep` … `OpsGrowFast`, `OpsGrowRate`)
- **`numC_fast`**: for every `a` there is a `K` with `a^k < numC k` for all `k ≥ K`. So no bound `a^k` holds.
- **The order of the logarithm is `k·log k`**: `numC_low`: `k^k ≤ (numC k)^2604` for `k ≥ 217·868²`; `numC_high`: `numC k ≤ k^(2k)` for all `k`. `numC_many`: `s^(s²) ≤ numC (217·s²)` for `s ≥ 1`. The constants are not sharp.
- `numC_mono`: `numC k ≤ numC (k+1)`. **`numC_rec`**: `n·numC (n+2) = Σ_{i=1..n} (Σ_{d ∣ i} d·indN d)·numC (n+2-i)`, `indN d` the number of names `ω^x` with `d+2` rows. At all ranks no recursion for `indN` is given.
- **How the many tapes arise.** `setup`: for `m ≥ 1` a tape with at most `8m²+8` rows with `m` heads `T 1 < … < T m`, after which a row `S (T m) z` can follow. `Nx.lower`: if `S (T i) z` can follow, so can `S (T j) z` for `j < i`, and after it a row `K`. `Nx.back`: if `N a` can follow, so can a second row like row `a`. With these two rules `branch_all` gives, for `m ≥ s+1+e`, `e²` further rows with `s^(0+1+…+(e-1))` different tapes, all proper prefixes of tapes of the cone, so of different ranks (`name_of_early`).
- `OpsGrowStep` states the raw steps on lawful tapes with their results (`step_FS_at`, `step_V_at`, `step_K_at`, `step_KF_at`, `open_at`); the older theorems only say that a lawful tape results.

## 2. Below `ε₀` (`OpsGrowMulti` … `OpsGrowValue`)
- **The recursion.** `aN x n`: the number of `t < ω^x` whose literal block of rank `ω^t` has `n` rows; `lN x j`: the number of `e < x` whose block of rank `ω^(ω^e)` has `j` rows. `aN_bag`: `aN x` counts the multisets for `lN x`, that is `Σ aN x n·Xⁿ = ∏_d (1-X^d)^(-lN x d)`, in the form of the recursion `bag_rec`. `lN_step`: `lN (tt (m+1)) j = lN (tt m) j + aN (tt m) (j-m-1)`, the last term only for `j ≥ m+1`, for the towers `tt 0 = 0`, `tt (m+1) = ω^(tt m)`. `numU_bag`, `kind_a`: `numU ε₀ (n+2)` counts the multisets for the numbers `d ↦ aN ε₀ (d-1)`.
- `count_e0`: the program `countL` computes the numbers for every bound. **`values_e0`**: for k = 2, …, 16: 1, 1, 2, 4, 9, 19, 42, 90, 196, 421, 908, 1942, 4159, 8859, 18855.
- **Known sequences.** `names_part`: below `ω^ω` there are exactly as many names with `n+2` rows as partitions of `n`; `terms_part`: the same for `aN ω n`. The sequence for `ε₀` is not the one of rooted trees (1, 1, 2, 4, 9, 20, …): the term with 7 rows is 19. No other name is claimed, and there is no closed form beyond the product.
- **Growth.** `le_e0`: `numU ε₀ (n+2) ≤ 2·5^n`. `ge_e0`: `2^k ≤ (numU ε₀ k)^12` for `k ≥ 6`.

## 3. Below `ε_(ω^ω)`
- The same recursion, `lN_step`, over all cells `(g,n)`: `g` none or an index `f < ω^ω`, with the weight `n+1` or `3+n+Σ (i+2)·c_i` for `f = Σ ω^i·c_i` (`cW_some`), in the order of the cells (`wts_list`, `count_ew`).
- **`values_ew`**: for k = 2, …, 16: 1, 1, 2, 4, 10, 23, 56, 134, 326, 785, 1901, 4579, 11045, 26563, 63862.
- **Growth.** `le_ew`: `numU (ε_(ω^ω)) (n+2) ≤ 2·6^n`. `ge_ew`: the lower bound of `ε₀`.

## 4. All tapes (`OpsGrowRate`)
- `tapC k`: the number of tapes with `k` rows in the chain cones together. **`numC_early`**: `numC k` is the number of those that are proper prefixes of tapes of the cones. So the difference counts the tapes that no row can follow. `numC_le_tapC`, `tapC_high`: `numC k ≤ tapC k ≤ k^(2k)`, the same order of the logarithm. `tapC_five`: `numC 5 < tapC 5`.

## [Computation], not in Lean
- `scratch/walk.cpp` lists all tapes of the chain cones with at most 16 rows. That the list is complete rests on a paper argument.
  - `tapC k`, k = 2, …, 16: 1, 1, 2, 5, 11, 31, 88, 242, 716, 2149, 6540, 20193, 63028, 198968, 634118.
  - `numC k`, k = 2, …, 15: 1, 1, 2, 4, 10, 26, 74, 212, 627, 1877, 5717, 17628, 55050, 173725. Quotients of neighbours rise from 2.96 to 3.16 at the end.
  - The difference, k = 2, …, 15: 0, 0, 0, 1, 1, 5, 14, 30, 89, 272, 823, 2565, 7978, 25243. From k = 9 on the tapes that no row can follow add between 14 and 15 percent to `numC k`.
- Quotients of neighbours at k = 16: about 2.13 below `ε₀`, 2.40 below `ε_(ω^ω)`.

## Correction to `run-index`
Its computed numbers of names below `ε_(ω^ω)` with 7, 8, 9 rows (22, 52, 119) are wrong; right are 23, 56, 134 (`values_ew`). The listing `EvT.lean` left out names whose exponents have more rows than the bound: `ω^(ε₀²)` has 7 rows, `ε₀²` has 9. For the same reason the largest name it gives for 7 rows, `ω^ω^(ε₀+1)`, is wrong; the new listing gives `ω^ω^(ε₀·2)` [computation]. The numbers up to 6 rows and the theorems of `run-index` are not affected. The old files are unchanged.

## Not covered
- From which rank on the growth is faster than exponential. It is somewhere above `ε_(ω^ω)`.
- The exact exponential rates below `ε₀` and `ε_(ω^ω)`, and sharp constants at all ranks.
- A recursion for `indN` at all ranks; exact values of `numC k` and `tapC k` in Lean.
- A lower bound for `tapC k - numC k` beyond `k = 5`.
- The entries of `BLOCKED-OPUS56.md`, and `x[n]` at epsilon numbers.

## Checks
Official build: 6449 jobs, exit 0. Audit (`scratch/AuditMain.lean`): 271 declarations, 23 without axioms, the others use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`; the two value lists use `decide +kernel`.
