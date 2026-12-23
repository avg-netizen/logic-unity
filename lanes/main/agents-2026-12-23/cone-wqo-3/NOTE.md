# Maps of rows between all tapes of the chain cones

New modules `RoadCrossRootOpsHigh{V,Rank,Law,Step,Tree,Wqo,Rel,Ord}`; nothing else was changed. They continue `../cone-wqo-2/NOTE.md`.
`InCh P`: `P` is reached from a chain base `family epsStep i`. `C = coreBound`. `LiftEmb`: a map of rows to rows of at least the same kind and level, with the condition on the chain of references. `rootKd`: the rows of the chain bases.

**Answers.**
1. Rows `V` below `C`: `LiftEmb P Q` gives rank `P` ≤ rank `Q` with exactly one exception, `VStep P Q`, and that is decidable.
2. From `C` on two laws of the proof below `C` fail, both already in the chain bases. **No pair was found where `LiftEmb` goes against the rank, apart from `VStep`.** That there is none is **not proved**.
3. A decidable relation on all tapes of the chain cones that is monotone for the rank: `RelA`. It is `LiftEmb` cut by the order of the tapes by rows, so it is monotone by construction. That the cut takes away only `VStep` is the open statement `LiftOrd`; it is proved below `C`.
4. `LiftEmb` and `RelA` are well-quasi-orders on all tapes of the chain cones, with rows `V`, with no bound for the rank and no hypothesis. Labels of type ω+2 are used (`V` above `⊤`), by `gap_rows'` of the lane `gap-ordinals`.

## Rows `V` [Lean]

- `VStep P Q`: `P` ends with a row `V`; `Q` has the same rows before it (parent, kind, level), and at the place of the `V` a row `K` or `F` that refers to the row before. In the order of the rows `V` stands above `K`, but a row `V` has nothing above it, and this is where a map can go against the rank.
- **`lift_rank_V`**: `P`, `Q` in chain cones, rank of `P` below `C`, `LiftEmb P Q`, not `VStep P Q`: rank `P` ≤ rank `Q`. `lift_rank_noV`: it is enough that `P` has no row `V`.
- **`vstep_rank`**: `VStep P Q`, rank of `Q` below `C`: rank `Q` ≤ rank `P`. So the exception cannot be left out. `noV_step`: the pair of `noV_needed` is one.
- `RelV P Q`: `P = Q`, or `LiftEmb P Q` and not `VStep P Q`. `relV_rank`, **`relV_wqo`**: monotone, and a well-quasi-order, for the tapes of rank below `C`.

## Which laws fail from `C` on [Lean]

- `base_high`: the first `n ≥ 8` rows of `rootKd` are a tape of a chain cone of rank at least `C`.
- `base_first` (11 rows, `… K4 N9 F9`): rows 10 and 11 refer to row 9, and the later one has the larger number. The law `sib` fails.
- `base_refs` (13 rows, `… K4 N9 F9 N9 S9,11`): row 13 refers to row 11, row 12 between them to row 9. So the references are no tree in preorder, and `refs` of `CoreL` fails.
- Both come from rows `N u` where `u` is a row `K`.

## The laws that hold for all tapes of the chain cones [Lean]

- **`cone_lw`**: `Good` and `JL`. `JL`: let row `i` be `N a` or `S t a`, and `a < r < i`. Then row `r` refers to `a` or later, or it is `N u` for a row `u` that is a `K`, and `a` belongs to the block of `u` (`Hh`: `F u`, or `S u z` with `z` in the block).
- `Lw.par`: with a second parent for the rows `N u` (the last open row of the block of `u`) there is a tree in preorder.
- **`tree_up`**: a map of these trees with the labels `lb` and the gap condition is a map as in `LiftEmb`. Labels: `R` 0; `N u` over a `K` 1 or 2; other `N` 3; `S` level + 3; `K`, `F` `⊤`.
- **`lift_wqo_all`**: in every sequence of tapes of chain cones there are `i < j` with `LiftEmb (P i) (P j)`.

## The order by rows [Lean]

- `Dl Q P` (decidable): at the first row that differs, `Q` has ended, or its row has smaller depth, or the same depth and a smaller kind and level.
- **`dl_iff`**: for tapes of chain cones `Dl Q P` holds exactly if `P` reaches `Q` and `P ≠ Q`. `dl_rank`: then rank `Q` ≤ rank `P`. `rank_dl`: a smaller rank gives `Dl`. **It does not tell whether two ranks are equal**, and nothing is said about that.
- `RelA P Q`: `LiftEmb P Q` and not `Dl Q P`. `relA_iff`: the same as `LiftEmb P Q` and `Q` reaches `P`. **`relA_rank`**, **`relA_wqo`**. **Remark (audit 18):** not `Dl Q P` alone, without any map of rows, is already decidable, monotone and a well-quasi-order on the chain cones (`order_alone`, `order_mono` in `audit-18/scratch/VacHigh.lean`). So these two properties of `RelA` do not measure what the maps contribute; `lift_wqo_all` does.
- `LiftOrd` (a definition, not a theorem): `LiftEmb P Q` and `Dl Q P` only for `VStep P Q`. `lift_rank_all`: under `LiftOrd` `LiftEmb` without `VStep` is monotone for the rank on all chain cones. **Remark (audit 18):** `LiftOrd` is sufficient for this; that it is necessary is not shown, since it also speaks about tapes of equal rank. `lift_ord_below`: it holds if the rank of `P` is below `C`.

## Not covered

- `LiftOrd` from `C` on. So `LiftEmb` itself is not known to be monotone there.
- That `LiftEmb` is transitive from `C` on, or a relation on names.
- A relation given by a map of rows alone that is proved monotone from `C` on.

## Computation (no proof)

- `all.cpp`: all states of the walk cut to 14 rows: 93006 tapes, all 3123633412 pairs with a tape and a later one that is not shorter: `LiftEmb` holds against the order for one pair, a `VStep`. Cut to 15 rows: stopped unfinished, no result.
- `all.cpp`, a second relation, by another tree with all rows `N u` over a `K` given one label: one pair against the order: `B B R N3 K4 F5 K6 F5 S5,8 K9 F10 K9 S5,12 N12` into the same with last row `N5`. So this variant is wrong. The labels 1 and 2 of `lb` keep these apart, and `tree_up` puts the relation of `lb` inside `LiftEmb`.
- `jl.cpp`: `JL` on 93007 states of 14 rows and on samples of 24 and 40 rows, before the proof.
- `op.cpp`, for `LiftOrd`: leave out every row `N u` over a `K` when the next row is `F u` or refers to a row strictly between them. In all 92950 tapes without `V` cut to 14 rows, and in 99360 states of a random walk with 26 rows, the rest is a tree in preorder with the plain references, and `sib` holds. The law of `LiftL.su` fails there only for rows `R` and for a row `N u` over a `K`; every example printed for the latter has the next row `N u` again (`… K4 N9 N9 K11`).

## Build

`build.sh` for the eight modules: completed, 6490 jobs, EXIT 0. `AuditMain.lean`: 156 declarations, 30 without axioms, the others only with `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`. A first version was committed as `f70bcf2`; there `lift_wqo_all` was for tapes without `V` and the rest was under a hypothesis `GapTop`, which is gone.
