# Rows that move a segment: more ranks at which the joint class is shorter

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0613-claude-opus56-new-saving`. **CROSS-ROOT itself stays open.**
Modules `RoadCrossRootUniqMove`, `UniqTall`, `UniqRange`. Official build 6313 jobs, EXIT 0; 90 theorems audited, only propext, Classical.choice, Quot.sound
(`scratch/build-summary.log`, `MoveAxioms.log`).

## 1. The two tapes of the search [Lean]
`tape8_joint`: `(0,1,2)(0,1,2,3)(0,1,2,3,4)(0,1,2,3,4,5)/3(3,4,5,6)(0,1,2,5,6,7)/3(3,4,7,8)(3,4,6,7,8,9)/3` is valid, stable, in `OrdZ`, of rank `ε_(ω^ω)`,
not in the recursive class; every tape of the class of this rank has at least 9 rows. `tape10_joint`: the same for the 10-row tape, `ε_(ω^(ω^ω))`, class at least 11.

## 2. The step [Lean]
The row `(s,a,b,u,n+1,n+2)/3` copies the rows `a..b-1`, puts them at the end, and hangs them over the row `u` instead of `s`; `b < u ≤ n`, `3 ≤ s < a`.
- `move_joint`: if `H ++ B ++ K ++ (B over u)` is in `OrdZ`, stable, of rank `x`, and `B` refers only to rows up to `s` and to itself, then `H ++ B ++ K ++ [that row]` is in
  `OrdZ`, stable, of rank `x`. One row in place of `|B|`.
- `pair_joint`: `(3,4,6,u,n+1,n+2)/3` moves the rows 4 and 5 `(0,1,2,3,4,5)/3 (3,4,5,6)/1`, which begin a shortest tape of the class at every attained `ε_f` (`tape_first`), but not every tape of the class: `S(0,1,2,3,4,5)/3(0,1,2,3,5,6)/3(3,5,6,7)(3,5,6,7,8)` of rank ε₀ is in the class [ninth audit, tape tool]. The theorem asks for them. The second becomes a copying row
  again and copies the first. Result: a limit row over `u` and a limit row over that one, in two calls. This is the row of the two tapes above.
- `odd_joint`: the row `(s,a,b,n+1,n+2)/2`, when only one row stands between the segment and the end.

## 3. Growth, and both savings together
- It grows. `tower_joint` [Lean]: `f` a tower of `i+1` letters `ω`, `i ≥ 2`: the class needs `i+9` rows; `OrdZ` has a tape with `i+8`, and one with `q+10` for `i = q+k`,
  `2 ≤ k < q`, so about half of the tower. `tower_gap`: the difference has no bound.
- At most one row is new, so the two kinds of row do not both occur in one tape that leads by unary calls to a tape of the class; whether one row can do both in several calls is open. `rows_stay` [Lean]: on a path of unary calls from `C ++ [r]`, `C` stable, all rows of `C` stay in place, unless the path goes through
  `C` itself (then `r` is useless). So a tape that leads to a tape of the class by unary calls has at most one row, the last, that is not a row of that tape [hand, from `rows_stay`]:
  either it copies digits or it moves a part of an exponent. `call_half` [Lean]: one copying call at most doubles the number of rows. Several calls in a row (as in
  `pair_joint`) could give more; I found no such family and have no proof that there is none.

## 4. Upper bounds for the least length in `OrdZ` at `ε_f` [Lean]
`f < ω^ω`, or `f < ε₀` a limit. The least length in the class is `L(f) = 6 + wN eC f` (`tapeS_good`): a digit `ω^g` costs 3 rows for `g = ω`, else `2 + nN g`.
`Saves f d`: `OrdZ` has a stable tape of rank `ε_f`, outside the class, with `L(f) - d` rows. The hypotheses are on the last digit (`expoL f` lists the exponents).
| theorem | `f` ends in | rows saved |
|---|---|---|
| `digits_save` | `ω^g·k`, `0 < m`, `2m ≤ k` | `m·eC g - 1` |
| `terms_save` | `ω^g`, and `g` ends, at any depth, in `ω^h·k`, `2m ≤ k`, `m(1+nN h) ≥ 2` | `m(1+nN h) - 1` |
| `finite_save` | `ω^n`, `n` finite, `2 ≤ m`, `2m ≤ n+1` | `m - 1` |
| `prefix_save` | `ω^m + ω^n`, `n < m` finite | `n + 1` |
| `last_save` | `ω^g`, and `g` ends, at any depth, in `ω^h·m`, `h` a tower of height `i > 0` | 1 |
| `last_chain` | the same with `i = q+k`, `2 ≤ k < q` | `k - 1` |

`low_save`: for **every** `f < ω^ω` except `ω` and `ω^2`, `OrdZ` has a tape of rank `ε_f` shorter than every tape of the class.
At `ε_ω` (class 9) and `ε_(ω^2)` (class 10) the search of `../short-in-ordz/NOTE.md` found nothing shorter [computation: all tapes up to 7 rows, restricted lists with 8 and 9 rows, many
tapes undecided at the caps]. `digits_save` contains `digit_joint` and allows limits `f ≥ ω^ω`.

Checked with the tape tool (`scratch/t.txt`, `t.log`): tower with `i = 7`, 14 rows (class 16); `ε_(ω+1)` and `ε_(ω^3)`, 10 rows; `ε_(ω^2+1)`, 11 rows; all in `OrdZ` with the expected rank.

## Later (23 December, `../lower-bound/NOTE.md`)
- Several calls: answered there. Two calls can save more than one (`two_calls`, `two_beat_one`), and any number of calls gives at most a factor 3 (`calls_bound`), for ends that are flat tapes and starts that are stable without their last row.
- `Saves f d` contains a tape of the class with exactly `L(f)` rows, so the statements of sections 3 and 4 are not empty. `tape8_joint` and `tape10_joint` alone do not say that the class has a tape of their
  rank; `tapes_both` does (9 and 11 rows).

## Not covered
- No lower bound for `OrdZ`. The table gives upper bounds; none is shown to be least.
- Limits `f ≥ ω^ω` whose last exponent has none of the listed ends, for example `ω^(ω^2)`; the prefix step for infinite exponents.
- Ranks above the `ε_f`, `f < ε₀`. Tapes left out as agreed: entry 7 of `BLOCKED-OPUS56.md`, the 7-row tape with the undecided part.
