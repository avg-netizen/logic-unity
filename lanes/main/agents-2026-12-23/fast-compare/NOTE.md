# CROSS-ROOT: the names below ε₀ in mathlib's fast-growing hierarchy

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-fast-compare`. Modules `RoadCrossRootOps{Call,Note,Late,BlockCall,NoteLaw,NoteFast,NoteRun}`. [Lean] unless marked. `f` with a prime is mathlib's: `F'_x = ONote.fastGrowing` at the notation of `x`, `x[i]' = ONote.fundamentalSequence`. `N = 2^(n+1)`. Chain cones: the cones of `family epsStep i`. Everything here is for ranks below ε₀.

## 1. Names and notations
- **`CNam.ofN : ONote → CNam`**, a program, with `ord_ofN`: `(ofN o).ord = o.repr` for `o` in normal form. It sums the names of the literal tapes `tapeP a` of rank `ω^a`, which lie in the cone of the first chain root (`tapeW_ok`).
- **`CNam.noteIso : NONote ≃o {u // u.ord < ε₀}`**, given by `ofN`, with the same ordinals. The inverse is only stated to exist; a program for it is `noteN` in `../coefficients`.

## 2. The sequences
- **The law, `CNam.fs_mathlib`, `fs_note`, `fs_ofN`**: for every limit `x < ε₀` and every `n`, `x[n] = x[N - 1 + shift x]'`. `shift : ONote → ℕ` is a program with values 0 and 1 (`shift_le`) and does not depend on `n`.
- **The shift**: write `x = … + ω^a`. `shift x = lateN a`. `lateN a` follows the last exponents of `a`; it is 1 if one of them, below the first level and as a whole, is `T·ω` with `T` one of `1, ω, ω^ω, …`, and 0 otherwise (`isTow_iff`, `wh_iff`).
- **At powers (`fs_pow_lim`, `S0`)**: `(ω^a)[n] = ω^(a[N - 1 + lateN a]')` for limits `a < ε₀`.
- **The simple rule `(ω^a)[n] = ω^(a[n])` is false**: `fs_www`: `(ω^(ω^ω))[n] = ω^(ω^(N+1))`, although `(ω^ω)[n] = ω^N`. `shift_values`: more values.
- **Reason (`OpsCall`, `OpsLate`, `OpsBlockCall`)**: the library's literal block of `ω^(ω^e)` is a power layer over the largest tower `t_m ≤ e`, with the block of the rest `s`, `e = t_m + s`. Copy steps and calls are the same under any layer (`MP.layer`, `LaterRow.layer`, `FirstRow.power`), so the exponent steps in `s` (`tower_law`).
- **mathlib's sequences have Bachmann's property (`mf_bach`)**; it is not in mathlib. `sys0`: they form an `FSys` on the ordinals below ε₀. `sysT`: so do ours, as `T0`.

## 3. `fast` against `fastGrowing`
For all names `u < ε₀` and all `n`:
- **`mathlib_le_fast`**: `F'_u (n+1) ≤ F_u n + 1`. **`fast_finite`**: equality for finite `u`.
- **`fast_le_mathlib`**: `2^(F_u n + 1) ≤ F'_(1+u) (2^(n+1))`.
- **`fast_between`** (`u ≥ ω`), `fast_note` (on notations): `F'_u (n+1) ≤ F_u n + 1` and `2^(F_u n + 1) ≤ F'_u (2^(n+1))`: the same index on both sides, no `+k`.
- `fast_omega_ge`: `F'_ω (N - 2) ≤ F_ω n` for `n ≥ 1`; at ω an exponential argument is needed. No such statement for other indices.

## 4. Runs of tapes
`P` a tape of a chain cone, `run = runK 1 1 P k` (every step counts), `m = max k |P|`, `F` the function of the names (`fast`).
- **`run_mathlib`**, rank `x`, `ω ≤ x < ε₀`: `F'_(log x) (k+1) ≤ run + 1` and `run + 4 < F'_x (2^(m²+3m+5))`.
- **`run_power`**, rank `ω^a`, `ω ≤ a < ε₀`: `F_a k ≤ run` and `2^(run+4) ≤ F_a (2^(m²+3m+4))`: the index is `a` on both sides. **`run_power_mathlib`**: `F'_a (k+1) ≤ run + 1`, `run + 4 < F'_a (2^(2^(m²+3m+4)+1))`.
- **`run_log`**, rank `x < ε₀`, `e = log x ≥ ω`: `F_e k ≤ run` for all `k`, and `2^(run+4) ≤ F_(e+1) (2^(m²+3m+4))` if `m ≥ K`. `K` depends on the rank only; it is only stated to exist.
- Used: `fast_le_hardy0` (`F_u ≤ H_(ω^u)`), `fast_log_le` (`F_(log u) ≤ H_u` for `u ≠ 0`; at 0 it fails), `power_bound`, `rank_bound` (the bounds for `hG chainG` on ordinals).

## Runs [Computation]
- `scratch/c1.py`, `c3.py`, `c4.py` made limit tapes of the cone of `family epsStep 0`; `tape-tool/tape.sh` gave their ranks and those of calls 0 and 1. The first guess (always entry `N - 1`) failed there; `law.py` states the law that was then proved.
- `scratch/TestLaw.lean`: on all 442 different triples with ranks below ε₀ the Lean programs `fundamentalSequence` and `shift` give the ranks of both calls; the shift is 1 in 39 of them.

## Not covered
- Ranks from ε₀ on, and `ω^x` at epsilon numbers.
- `H_(ω³·x)` as a bound was not stated. `run_power` and `run_log` bound the run by index `log x` directly, which was the purpose.
- A computed `K` in `run_log`, and finite `log x` there: since done, `run_log_all` in `../coefficients/NOTE.md`.
- `fastGrowing` at argument 0 (it is 0 at successors), and mathlib's `fastGrowingε₀`.
- Nothing is said about provability or totality in theories. There is a literature on this hierarchy; no consequence is claimed.

## Checks
`build.sh`: 6425 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit `scratch/AuditMain.lean` with `RoadCrossRootMain`: 183 declarations, all with at most propext, Classical.choice, Quot.sound; 1 uses none. No `sorry`, no `native_decide`. The proof of `ready_step` repeats a part of the library's `Block.diagonal_rank`.
