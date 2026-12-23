# CROSS-ROOT: fundamental sequences and Hardy functions on canonical names

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-fund-seq`. Modules `RoadCrossRootOps{Fund,FundSum,Hardy,FundEx}`. [Lean] unless marked. `CNam`: the canonical names, one for each ordinal below `height εF`. The library had no fundamental sequence on names before; the calls, their prefix order and `step_join` were there.

## The sequence (`OpsFund`)
- **`cone_total`**: in the cone of a `Root`, of two tapes one is always in the cone of the other, also at equal rank. **`limit_unique`**: a cone has at most one limit tape of each rank.
- `limN P h`: the first limit tape after the calls of rules 2 and 5, by search; `tie_ends`: it exists for every tape of limit rank.
- **`fs u n`**: total program. Limit `u`: the canonical name of call `n` of the limit tape of `tapeC u`. `fs (u+1) n = u`, `fs 0 n = 0`.
- **`fs_lt`** (`u ≠ 0`): `fs u n < u`. For limits: **`fs_strict`** (strictly increasing in `n`), `fs_cofinal`, **`fs_lub`**, **`fs_sup`** (supremum `u`). `fs_mono` for all `u`.
- **`fs_any`**: if `N` is a limit tape of rank `u` in any chain cone, call `n` of `N` has rank `fs u n`. So the sequence does not depend on the choice of the canonical tape inside the chain cones.
- **`bachmann`**, no further hypothesis: `u[n] < v < u` implies `u[n] ≤ v[m]` for every `m`, so also for `m = 0`. The strong form is true. Reason: the calls of a limit tape are prefixes of each other, and a prefix of smaller rank stays in place along every walk (`keep`). `bach_tape`: the same for two limit tapes in the cone of any `Root`.

## Sums and multiples of ω (`OpsFundSum`)
- **`fs_add`**: for a limit `v`, `(u+v)[n] = u + v[n]` if no part of `u` is smaller than the first part of `v`.
- **`fs_add_all`**: for every `u` and limit `v`, `(u+v)[n] = keepC u v + v[n]`; `keepC u v` is the sum of the parts of `u` that `v` does not absorb. `fs_add_le`: always `≤ u + v[n]`. `fs_last`: the last part gives the sequence.
- **`fs_mulW`**: `(u·ω)[n] = leadP u · 2^(n+1)`. **`fs_mulW_iff`**: equal to `u·2^(n+1)` exactly for `u = 0` and powers of ω.
- The unrestricted laws are false: `fs_add_fails` (`1+ω`, every `n`), `fs_mulW_fails` (`x = ω+1`, every `n`), both in `OpsHardy`.

## Hardy and fast-growing functions (`OpsHardy`)
- `Down k u v`: steps `x → x[k]` lead from `u` to `v`. `down_fs`, `Down.mono`, **`down_all`** (every `v ≤ u` is reached for all large `k`).
- **`hardy`**: `H_0 n = n`, `H_(x+1) n = H_x (n+1)`, `H_x n = H_(x[n]) n`. **`fast`**: `F_0 n = n+1`, `F_(x+1) n = F_x^(n+1) n`, `F_x n = F_(x[n]) n`. Total programs, by well-founded recursion on names.
- No hypotheses: **`hardy_strict`**, **`fast_strict`** (strictly increasing in the argument); **`hardy_lt`**, **`fast_lt`** (`v < u`: the function of `u` is larger from some argument on); `hardy_inj`.
- **`hardy_add`**: `H_(u+v) = H_u ∘ H_v` under the condition of `fs_add` (here `v` need not be a limit); `hardy_add_all`: for all sums `H_(u+v) = H_(keepC u v) ∘ H_v`.
- For powers `p` of ω: `hardy_nsmul` (`H_(p·k)` is the `k`-th iterate of `H_p`), **`hardy_mulW`** (`H_(p·ω) n` is the `2^(n+1)`-th iterate at `n`).
- `hardy_omega`: `H_ω n = n + 2^(n+1)`. `hardy_powW`: `H_(ω^k) = hPow k`, a recursion on numbers. `fast_le_hardy`: `F_k ≤ H_(ω^k)` for finite `k`.

## At ω^ω, and outside the cones (`OpsFundEx`)
- **`fs_omW`**: `(ω^ω)[n] = ω^(2^(n+1))`; `hardy_omW`.
- **`two_seqs`**: two limit tapes of `OrdK`, both of rank ω, with the sequences `2^(n+1)` and `1+2^(n+1)`. The second lies in no chain cone. So the cone hypothesis of `fs_any` is needed.

## Runs [Computation]
- `T5.lean`: 331 tapes from walks (index 0 or 1, at most 60 rows) from the limit tape of ω^ω; 86 of them are limit tapes with node rows only, where `score` gives the rank. For Bachmann's property 194 pairs of these with `x[0] < y < x`; no failure for `n` = 0 to 3.
- `T7.lean`, on names, 79 s for all: the tapes of `ω[1]` (4) and `ω²[0]` (ω·2), `H_2(3) = 5`, `H_ω(1) = 5`. `fast` was not run.

## Not covered
- `(ω^x)[n]` for general x: only `ω^(e+1)` (through `fs_mulW`) and ω^ω have a formula. At epsilon numbers `fs` is defined and has all general properties, but no formula is given.
- The relation of `F_x` to `H_(ω^x)` beyond finite `x`: it needs ω^x for general x, which is out of scope.
- `hardy_lt` and `fast_lt` give existence of the bound; no program for it.
- No provability statement (totality in a given theory) is made.

## Checks
`build.sh`: 6315 jobs, EXIT 0, no warning in the new modules (`scratch/build-summary.log`). Audit (`scratch/AuditMain.lean`, together with `RoadCrossRootMain`): 136 declarations, all with at most propext, Classical.choice, Quot.sound; 3 use none. No `sorry`, no `native_decide`.
