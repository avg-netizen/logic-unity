# Least length beyond the class, ranks ε_f with f < ω^ω

Modules (sources `scratch/gen_near.txt`, `scratch/gen_half.txt`): `RoadCrossRootUniqNear`, `RoadCrossRootUniqHalf`.
`cD (.low f) = 3 + Σ n_i(2+e_i)` for `f = Σ ω^(e_i)·n_i`. Lengths of whole tapes include the 3 rows of `stem`.

## Proved [Lean]
In-place block against the class:
- `place_len`, `place_class`: for `f < ω^ω` the in-place block `pTape (ep f z)` and `tapeS (.low f)` have the same
  length `cD (.low f)`. The difference is 0. `place_other`: at `f = 0` the two blocks are not the same.

Lower bound inside cones, for every tape `P` (no block or class hypothesis on `P`):
- `cone_floor`: `N` a root, `N` reaches `stem ++ B`, `B` and `X` blocks, `InPlace B (initial X)`, `N` reaches `P`,
  `P` has the rank of `X`. Then `(stem ++ X).length ≤ P.length`.
- `family_least`: for `Jumps T F`, `Nf t`, `val t < ε_(ω^ω)`: `stem ++ pTape t` is shortest among all tapes of rank
  `ω^(val t)` reached from `family T n`. `family_eps`: at rank `ε_f` the class length is this minimum.

Outside the cones the class is not shortest:
- `again_rank`: if `H ++ B` is valid and stable, `2 ≤ |H|`, `0 < |B|`, and `H ++ B ++ (B lifted by |B|)` has rank `a`, then
  `H ++ B ++ [([|H|+1, n+1, n+2], 1)]`, `n = |H ++ B|`, is valid, stable and has rank `a`. One row for a second copy.
- `half_tape`: if `f < ω^ω` and the last digit of `f` is `(X, 2m)`, `m > 0`, there is a valid stable tape of rank `ε_f`,
  extending `stem`, with `m(2+|X|) - 1` rows fewer than the class.
- `half_nat`: at `ε_(2m)`, `m > 0`: `2m+7` rows, the class needs `4m+6`. `gap_unbounded`: against the length of `stem ++ tapeS (.low f)` the saving has no bound. That this tape is a shortest one of the class at its rank is `class_least` in `RoadCrossRootUniqGap`; both together: `shorter_both`.
- `seed_shorter`: `RankWidth.seed` (older module `RankWidthSeed`) has rank `ε₀` and 5 rows; the class needs 6.
- `short_outside`, `seed_outside`: a tape of rank `ε_f` shorter than the class is reached from no `family T n`.

## Not covered
- No lower bound over all valid tapes, and no claim that the short tapes above are shortest.
- What stops it: `cone_floor` compares ranks of tapes in one cone, where calls are linearly ordered. The short tapes are in
  no cone of a chain. They are also not `Block`s [hand]: the copying row has length 3 and step 1, and `seed` has a row
  `([0,1,2,4,5],2)`; neither is `Linked`. The length theorems for blocks and for tapes the parser reads do not apply to them.
- `half_tape` treats only the last digit, only an even coefficient, and one copying row.

## Searches [computation]
- `gen_t1.txt`: 15 indices `f < ω^ω`, equal lengths in all cases.
- `gen_t2.txt`: all valid stable tapes with 3, 4, 5 rows (7, 108, 3623). The evaluator `ev` (settle `M`, take off summands,
  read the last block) reads 1, 5, 24 of them; the first `ε₀` read is at 5 rows. The unread ones (6, 103, 3599) are not
  decided, so this does not show that 5 is least. `ev` itself is not proved correct.
- `gen_t3.txt`: tapes with 6 rows that extend the stem: 216 read, 35338 not.
- `gen_t4.txt`: copying rows applied `k = 1..4` times to `stem`: `ev` gives the finite ranks 2, 4, 8, 16 with `3+k` rows,
  so nested copying may save much more than one half. Not proved, and not computed for ranks `ε_f`.
