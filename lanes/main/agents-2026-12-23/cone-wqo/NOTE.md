# A structural well-quasi-order on the tapes of the chain cones, below C

New modules `RoadCrossRootOpsNest{Seq,Map,Law,Step,Wqo,Emb,Main,Anti,Cov}`; nothing else was changed.
`InCh P`: `P` is reached from a chain base `family epsStep i`. `C = coreBound`, the rank of `B B R N3 K4 F5 K6 N6`. `pairR b`: the tape `B B R N3 K4` with `b` pairs `F5 K`.

**Answer: below each `θ < C` there is such a relation, `NestEmb`. It is decidable, monotone for the rank, and a well-quasi-order. Below `C` as a whole it is still monotone, but there is an infinite antichain. From `C` on nothing is proved.**

## The relation

`NestEmb P Q` (`OpsNestEmb`): there is a strictly increasing map `f` of the rows of `P` to the rows of `Q` such that
1. a row and its image have the same kind and level. `N` has level 1, `S t z` has the level of its label `t` plus 1, and `K` and `F` count as one kind;
2. the row to which a row `i` refers goes to a row on the chain of references from `f i`;
3. (gap condition) the rows of that chain strictly between them have at least the kind and level of row `i`, in the order `R < N < S` (by level) `< K,F < V`.

No rank occurs in the definition. `decNestEmb` is a program (a search over all maps, so exponential).

## Theorems [Lean]

- **`nest_rank`**: `P`, `Q` in chain cones, rank of `P` below `C`, `NestEmb P Q`: the rank of `P` is at most that of `Q`. No bound on the rank of `Q`.
- **`nest_wqo`**: `θ < C`; every infinite sequence of tapes of the chain cones with ranks below `θ` has `i < j` with `NestEmb (P i) (P j)`.
- `nest_refl`, `nest_trans`: reflexive and transitive on the tapes of the chain cones with rank below `C`.
- **`nest_names`**, `nestC_ord`, `nestC_antisymm`, `nestC_refl`, `nestC_trans`: the same for names `u`, by their least tapes `leastT u`; there it is a partial order.
- **`nest_antichain`**: tapes `P 0, P 1, …` of the chain cones, all of rank below `C`, with no `NestEmb (P i) (P j)` for `i ≠ j`. Stronger: no injective map of the rows from row 3 on keeps kind and level; references and gap condition are not used. So no relation with exact levels is a well-quasi-order on all these tapes.
- **`gap_needed`**: without condition 3 the relation is not monotone: `B B R N3 K4 F5 K4` maps into `B B R N3 K4 F5 N4 K7`, which has the smaller rank. Both are in a chain cone and below `C`.
- **`row_order`**: for ranks below `C` the smaller rank has the lexicographically smaller sequence of (depth, number) of the rows.
- **`cov_not_nest`**, **`nest_not_cov`**: comparison with `covP` where both apply. The tapes of `2` and `ω^2`: `covP` holds, `NestEmb` fails. The tapes of `ω^2` and `ω^ω`: `NestEmb` holds, `covP` fails. So neither contains the other. All three tapes are in a chain cone.

## Proof

A tape is read as a sequence of pairs (depth in the tree of references, number of kind and level). `NestL W g n` (`OpsNestStep`) adds to the laws of `growth-limit`: siblings do not increase in number (`sib`), and if a later row has the same number as an earlier one with no smaller number on the way, its subtree is lexicographically at most the earlier one (`std`).
`NestL.reach`: every tape reached from such a tape satisfies the laws and is equal or lexicographically smaller. `pair_nest`: the laws hold for `pairR b` with `W = b+1`.
`RMap.not_lx` (`OpsNestMap`): under these laws a tape does not embed in a lexicographically smaller one. Together: `nest_rank`.
`rmap_wqo` (`OpsNestWqo`): below the rank of `pairR b` there are at most `b+5` numbers; the well-quasi-order follows from the library's theorem for forests with a gap condition (`gForest_wqo`).
Antichain (`OpsNestAnti`): from `pairR (k+1)` each round makes one new row `S`, one level higher; at the end one more row of the top level is made. `P k` has two rows `S` of level `k+2`, one of each smaller level from 2 on, and none above.

## Not covered

- **Ranks from `C` on.** The laws `sib` and `std` fail already in the base tape `B B R N3 K4 F5 K6 N6 K4 N9 F9 …`, so the proof stops there. Monotonicity from `C` on is open.
- Whether a relation that lets the level grow is monotone and a well-quasi-order below `C` as a whole. Open; only the computation below. Unbounded levels would need a gap theorem for infinitely many labels, which the library does not have.
- The antichain consists of tapes of the chain cones. It is not proved that they are the least tapes of their ranks, so for names below `C` as a whole nothing is stated.
- `covW` was not compared. No tapes outside the chain cones.

## Computation (no proof)

`emb.cpp`, `emb2.cpp`: all tapes reached from a start tape with at most L rows, all pairs, against the order of the walk; `remb.cpp`: random samples. Start `B B R N3 K4 F5 K6 F5 K8 F5` unless stated.
- Without the gap condition, at most 10 rows: 325 tapes, 52650 pairs, 22 failures. The smallest is the pair in `gap_needed`.
- With it, at most 13 rows: 8221 tapes, 33.8 million pairs, 286855 embeddings, no failure. A second start tape with rows `S`: 8297 tapes, 34.4 million pairs, no failure.
- Level allowed to grow (`VAR 3`, `VAR 5`): no failure in these samples below `C`, nor in six samples of 900 tapes with at most 24 rows from a tape with three levels of heads.
- From the tape of `C` on, at most 13 rows: 8557 tapes, 36.6 million pairs, no failure for `VAR 2` and `VAR 3`. For `VAR 5` (numbers compared across kinds) `B B R N3 K4 F5 K6 N6 K4 N9 F9 S9,10` goes into the smaller `B B R N3 K4 F5 K6 N6 K4 N9 F9 N10 K12 N10`.
- `rstd.cpp`, `rstd3.cpp`: `sib` and `std` on random walks before the proof, 1.5 million steps, no violation below `C`.

## Build

`build.sh` for the nine modules: completed, 6465 jobs, EXIT 0. `AuditMain.lean`: 252 declarations, 69 without axioms, the others only with `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
