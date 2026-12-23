# A lower bound for tapes that lead to the recursive class by calls

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-*-claude-opus56-lower-bound`. **CROSS-ROOT itself stays open.**
Modules `RoadCrossRootUniqCalls`, `RoadCrossRootUniqTwice`. Official build 6315 jobs, EXIT 0; 84 theorems audited, at most propext, Classical.choice, Quot.sound
(`scratch/build-summary.log`, `CallsAxioms.log`).

A *call* here is `Unary P Q`: a step with one result (last row dropped, successor row dropped, or copy with completions). `L(f) = 6 + wN eC f` is the least number of
rows of the recursive class at `ε_f`, for `f < ω^ω` or `f < ε₀` a limit (`Att`).

## For which tapes the bound holds
- The end `Q` is **flat** (`FlatTape`): after the stem the rows `(0,1,2,3,4,5)/3 (3,4,5,6)/1`, then only limit rows over rows from 5 on and rows `(3,4,j,j+1)/1`.
  `class_flat` [Lean]: at every `ε_f` with `Att` a shortest tape of the class is flat, so there is such a `Q`. Not every tape of the class is flat: `(3,4,5,6)/1 (3,4,5,6,7)/2` after `(0,1,2,3,4,5)/3`, six rows, is in the class [computation with the proved test `in_iff`].
- The start `P` is any valid tape that is stable without its last row (every stable valid tape is: `stable_drop`). It need not be in `OrdZ`.

## 1. One call [Lean]
- `call_bound`: `Unary P Q`, `Q` flat, `P` as above with `p` rows: `|Q| ≤ p` or `|Q| ≤ 2p-6`.
- `call_floor`: if also `P` has rank `ε_f` and `Q` is in the class: `p ≥ L(f)` or `p ≥ (L(f)+6)/2`.
- `one_exact`: at `ε_(2m-1)`, `m > 0`, the least number of rows one call away from a flat tape of the class is **exactly `2m+5`** (class `4m+4`).
- Against the table of `../new-saving/NOTE.md` [hand]: for `f = ω^g·2m`, `digits_save` gives `L/2+4` rows, the bound is `L/2+3`. So the two agree up to one row there. For the
  other lines of the table (small last digit, towers) the bound `L/2+3` is the same, and it is not shown that the table is best.

## 2. Any number of calls [Lean]
- `calls_bound`: `Q` flat, reached from `P` by any number of calls: `|Q| ≤ max (p+1, 2p-6, 3p-16)`. So calls do **not** halve again and again; the factor is 3 at most.
- `calls_floor`: with rank `ε_f` and `Q` in the class: `p ≥ L-1` or `p ≥ (L+6)/2` or `p ≥ (L+16)/3`. `calls_third`: `p ≥ (L+16)/3` whenever `L ≥ 14`.
- Why [the proof, `path_bound`]: all rows but the last are rows of `Q` or are dropped. A copy of several rows can go on only if its last row comes from a row
  `(3,4,j,j+1)/1`. It is then `(a,b,n,n+1)/1`, and the next copy ends in a limit row, where the path stops (`big_copy`, `node_end`). If `(a,b) = (3,4)`, nothing flat is
  written any more (`stub_dead`). Copies from the rows 1 to 3 bring completions and at most two more rows (`low_start`, `weird_end`).
  So at most two calls of a path copy more than a bounded number of rows into `Q` [hand, read off the proof; not a theorem of its own].
- **Two calls really save more than one**, `two_calls`, `two_save`: `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)`. The class needs `23+3q` rows. The stable tape `twP q` of
  `OrdZ` with `22+q` rows leads by a call to a tape with `22+2q` rows and by a second call to the shortest tape of the class. The first call copies `q` limit rows and a row
  `(3,4,j,j+1)/1`, whose image copies `q+2` rows. `two_beat_one`: for `q ≥ 16` every `P` one call away from a flat tape of the class of this rank has more rows than `twP q`.

## 3. Growth
Let `m(f)` be the least number of rows of a `P` as above of rank `ε_f` that leads by calls to a flat tape of the class. For `L(f) ≥ 14`: `(L+16)/3 ≤ m(f) ≤ L`. In the family `m(f)` is
between `(L+16)/3` and `(L+43)/3`, that is between `13+q` and `22+q` (`two_beat_one`). So a third of the class minimum is reached up to 9 rows, and three or more calls gain at most these 9 rows there.

## 4. The audit point: does the class have a tape of that rank?
- `Saves f d` contains a tape of the class with exactly `L(f)` rows. So `tower_gap`, `low_save`, `tower_joint`, `omega_joint` and every `*_save` are not empty statements. The two tapes are written out in
  `tower_gap_both` and `low_save_both`.
- `tape8_joint` and `tape10_joint` do not say it. `tapes_both` does: the class has tapes of these ranks with 9 and 11 rows, and none with fewer.
- `class_floor`, `digit_joint`, `eps_joint`, `seed_joint` (`UniqBack`) do not say it; `class_least` and `class_eps` (`UniqGap`) do.

## Checks [computation]
- `scratch/chk.cpp`: for all flat beginnings with up to 10 rows and all last rows (2369600 tapes, 104460 at the cap of 60 steps or 300 rows) no path breaks a bound, as far as it was followed. The bound for one call is reached for every number of
  rows from 4 to 10 before the last. The general bound is reached with 3 and with 6 to 9 rows; with 4 and 5 rows it is one row too high, with 10 rows 17 against 16 found.
- Tape tool (`scratch/tw.log`): `twP 1`, `twP 2`, `twP 4` are valid, in `OrdZ`, not in the class, with the expected rank.
- A family with `17+q` rows and a class minimum of `18+3q` (`scratch/fam2.log`) has a last row that is completed later, so its tapes are not stable; it is not in the library.

## Not covered
- Tapes that lead only to tapes of the class that are not flat. Tapes of `OrdZ` made with sums, ω-pointers or assembled blocks and not by calls. So there is still no lower bound for all of `OrdZ`.
- Tapes that are not stable without their last row.
- Whether two calls beat one for some `f < ω^ω`. The factor 3 is shown to be reached only in the family.
- The entries of `BLOCKED-OPUS56.md`.
