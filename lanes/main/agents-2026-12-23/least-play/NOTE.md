# The least final counter, and multisets with few or many calls put back

Three new modules `RoadCrossRootBases{Least,CutB,Hydra}`; no existing module was changed. `H_u` is `hardy u`, `F_u` is `fast u`. Tapes "of a chain cone" are reached from some `family epsStep m`; `Cn P u`: such a tape with the rank named `u`.

## 1. The least final counter [Lean]

One counter, raised by rule 3 only; finitely many tapes of the chain cones. `leastC s k` is the least final counter for the names `s` of the ranks (`play_iff`, **`play_least`**: the same on tapes, over all strategies).

**Is it enough always to move a tape whose last part is greatest?**
- **`greedy_least`** (names of the ranks), **`greedy_tapes`** (tapes, `RoadCrossRootWqoPlay`, audit-14): yes for a suitable choice at ties: some play of this kind attains the least final counter. "Shortest" always refers to the counter, not to the number of steps.
- **`greedy_ties`**: not every one. Ranks `ω+1` and 1, `k = 0`: both last parts are 1. Moving `ω+1` first ends at 6, the least value; moving the other first ends at 10. `ties_tapes`: the same on tapes. No pair with a smaller natural sum fails [hand]: without a limit part all plays end at the same counter, and with rank ω and a finite rank the limit goes first.

What decides at ties:
- **`least_lim`**: a limit step is always as good as any other step. So only the order of the final 1s matters.
- **`least_fin`**: a tape of finite rank `i` can wait to the end and adds exactly `i`.
- **`least_tie`**: tapes `b + m_i` with the same limit `b`, and finite ones: first the tape with the least `m_i`.
- Different limit parts: no rule by ranks alone was found, and two natural ones fail [computation, exact, `scratch/least.py`, `fail.py`]:
  - shortest tail first fails at `ω·2+2` and `ω+1`, `k = 0`: 4123 is least, the rule gives 1048599;
  - greatest limit part first, then shortest tail, held for all 192 pairs and 112 triples tried below `ω^2`. It fails at `ω²+1` and `ω·9+1`, `k = 0`: there `ω·9+1` has to go first. With `ω·c+1`, `c ≤ 8`, it still holds. For `ω²+2` and `ω·c+1` the best first move is `ω²+2` up to `c = 16` and the other tape from `c = 17` on (tried for all `c ≤ 25`, `audit-14/scratch/fail25.py`); for `ω²+1` and `ω·c+2`, `6 ≤ c ≤ 13`, it is `ω²+1`.

**Bounds**
- **`least_total`**: `k + Σ (H_u(k) - k) ≤ leastC s k`. All single runs add up, not only the largest counts. Equality for `m` tapes of rank ω.
- **`least_copies`**: `m ≤ 2^l` tapes of the same limit rank `a`: `leastC + l ≤ H_a(k+l)`. For every `k`.
- `least_upper`, `least_rows`: the same bound for different ranks `u ≤ a`, `a` a limit, if the descent from `a` with index `k` passes them; enough is `rowsC u ≤ 2^(k+1)+2`.
- So for `m ≤ 2^l` tapes of rank `a = ω^e`, `e ≥ 1`, the least value lies between `H_a(k)` and `H_a(k+l)`, while the greatest is `H_a` applied `m` times to `k` (`play_greatest`, `hardy_nsmul`).

**Values**
- **`least_omega`**: ranks `ω+m_1, …, ω+m_r` with `m_1 ≤ … ≤ m_r`: `k + Σ m_i + Σ_i 2^(k+m_1+…+m_i+1)`. `least_omegas`: `m` tapes of rank ω: `k + m·2^(k+1)`. `least_two`; `least_one`: one tape, `H_u(k)`.
- `least_lim`, `least_fin`, `least_tie` give a recursion in general; with different limit parts it needs a minimum over the choices. No closed formula from the parts is known.

Tool for all of this, **`play_sim`**: replace each name by one that its descent with index `k` passes, and `k` by `j ≤ k`; then for every play there is one that ends earlier by at least `k-j`.

## 2. At most `b` calls put back [Lean]

One step takes away a tape and puts back at most `b` tapes, each one step below it; also none may come back, for every rank. So a tape of rank 0 can be taken away, and this counts as a step.

- **`b = 1`** (`IsRk.cutB_one`, `cutB_call_one`): the natural sum of the `1 + rank`. The 1 comes from taking away tapes of rank 0; it matters only for finite ranks.
- **`b ≥ 2`** (`IsRk.cutB`, `cutB_call`, `cutB_drop`): the natural sum of the `fB b (rank)`, where, for `x = ω·q + n`,
  **`fB b x = b^x + (1 + b + … + b^(n-1)) = ω^q·b^n + (1 + b + … + b^(n-1))`** (`fB_eq`), `b^x` the ordinal power.
- So `b` matters only through the finite part `n`. **At `x = ω·q` the rank is `ω^q` for every `b ≥ 2`** (`fB_limit_eq`): rank ω gives ω, rank ω² gives `ω^ω`. With any finite number of calls it is `ω^x` (`cut_call`).
- `cutB_fin`: finite rank `n`: the number `1 + b + … + b^n`. `cutB_tape`: rank `ω·q+n`.
- Steps on tapes: `CallS` in cones of roots, `DropS` for all ranked tapes (as in `natural-sum/NOTE.md`). `IsRk.cutB` is for any relation.

## 3. `k+1` copies at the counter `k` [Lean]

`PlayH` on names, `HydT` on tapes. Rule 3 puts back `k+1` copies and raises the counter by 1; taking away a tape at rule 1 also raises it by 1. Rules 2, 4, 5 put back one tape and keep the counter; for finite ranks rule 4 does not occur.

- **`hydra_greatest`, `hydT_greatest`**: for one tape of finite rank `i` the greatest final counter over all strategies is `hydN i k`: `hydN 0 k = k+1`, `hydN (i+1) k` is `hydN i` applied `k+1` times to `k+1`. `hydra_list`: several finite ranks, the least rank first.
- **`hydN_bounds`**: `F_i(k) ≤ hydN i k < F_i(k+1)`, and `hydN i k ≤ H_(ω^i)(k)`.
- `hydN_one`: `2k+2`. `hydN_two`: `(k+3)·2^(k+1) - 2`.
- **`hyd_between`**: for every name `u`, `F_u(k) ≤ hyd u k < F_u(k+1)`; `hyd u k` is the final counter when the copies are finished one after the other (`hydT_play`: a play on tapes). This compares with `F` at `u` and needs no `ω^u`.

## 4. Examples

[Lean] `greedy_ties`, `ties_tapes`. `cutB_ex`: rank 1, `b = 2`: 3; rank ω: ω for every `b ≥ 2`; rank ω+1: `ω·b+1`. `hyd_ex`: `hydN` at ranks 1, 2, 3 for `k = 0`: 2, 4, 14; `H` at ω, ω² for `k = 0`: 2, 10.

[computation] `scratch/check.py`, all cases agree with the theorems: least value against all plays, 45 cases; `least_omega` 102; `least_copies` 16; ranks with at most `b` back, 6. Copies, every order tried:

| Ranks | `k` | least | greatest |
|---|---|---|---|
| 1 | 0, 1, 3 | 2, 4, 8 | 2, 4, 8 |
| 2 | 0, 1 | 4, 11 | 4, 14 |
| 1, 1 | 1 | 8 | 10 |
| 1, 1, 1 | 0 | 9 | 14 |
| 1, 2 | 0 | 8 | 38 |

## Not covered

- A rule or formula for the least value when the limit parts differ. The failure at `ω²+1`, `ω·9+1` is a computation with exact numbers (towers in hereditary base 2), not a theorem.
- `d = 1` or `t = 1`; tapes outside the chain cones in parts 1 and 3.
- Exactly `b` calls put back in place of at most `b`.
- In part 3: the greatest value for infinite ranks (only one play is given), the least value, and `H` at `ω^u` for infinite `u`.
- Nothing here says that a tape has a rank.

Build: `build-summary.log` (6446 jobs, EXIT 0). All 103 theorems use at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/AxL.lean`).
