# A relation on the tapes below C that lets the level grow

New modules `RoadCrossRootOpsLift{Law,Step,Up,Map,Emb,Main,Stat,Gap,Anti}`; nothing else was changed. They continue `../cone-wqo/NOTE.md`.
`InCh P`: `P` is reached from a chain base `family epsStep i`. `C = coreBound`. `pairR b`: the tape `B B R N3 K4` with `b` pairs `F5 K`. `NoV P`: no row `V` in `P`.

**Answers.**
1. The antichain exists for names: a small change of the tapes gives least tapes.
2. The relation in which a row may go to a row of higher level is monotone for the rank below `C`. One condition is needed: the second tape has no row `V`. Least tapes below `C` have none.
3. The well-quasi-order for it below `C` is **not proved** here. It is reduced to one statement about finite ordered trees, `GapLaw`. [Later the same day `GapThm` and `GapLaw` were proved, `../gap-law/NOTE.md`; so it holds with no hypothesis, `names_wqo`, `cone_wqo`. What is said below about them as open is out of date.]
4. Not needed.

## The relation

`LiftEmb P Q` (`OpsLiftEmb`): there is a strictly increasing map `f` of the rows of `P` to the rows of `Q` such that
1. the image of a row has at least its kind and level, in the order `R < N < S` (by level) `< K, F < V`. So `N` may go to `S`, `S t z` to a row `S` of higher level, and also `R`, `N`, `S` to `K` or `F`. A relation that also keeps the kinds is contained in it;
2. the row to which row `i` refers goes to a row on the chain of references from `f i`;
3. the rows of that chain strictly between them have at least the kind and level of row `i`.

It is decidable (`decLiftEmb`, a search over all maps, exponential) and contains `NestEmb` (`nest_lift`).

## Theorems [Lean]

- **`lift_rank`**: `P`, `Q` in chain cones, rank of `P` below `C`, `NoV Q`, `LiftEmb P Q`: the rank of `P` is at most that of `Q`.
- `lift_refl`, `lift_trans`: on the tapes of the chain cones with rank below `C`.
- **`liftC_ord`**, `liftC_antisymm`, `liftC_refl`, `liftC_trans`: for names below `C`, by their least tapes; a partial order there. `least_noV`: these least tapes have no row `V`.
- **`noV_needed`**: without `NoV Q` it fails: `B B R N3 K4 F5 K6 F5 K8 F5 S5,10 V` goes into `B B R N3 K4 F5 K6 F5 K8 F5 S5,10 K11 F12 S12,13 V`, which has the smaller rank; both are in a chain cone and below `C`.
- **`names_antichain`**: names `U 0, U 1, …` below `C`; for `i ≠ j` no injective map of the rows from row 3 on of the least tape of `U i` into those of `U j` keeps kind and level. So `nestC` is not a well-quasi-order on the names below `C`.
- **`lift_wqo`**, **`lift_names`**: **under the hypothesis `GapLaw`**, `LiftEmb` is a well-quasi-order on the tapes of the chain cones with rank below `C` and without a row `V`, and `liftC` on the names below `C`. `gap_law`, `lift_names'`: `GapThm` implies `GapLaw`, so it suffices too.
- **`level_wqo`**, `bad_levels`: with no hypothesis: on the tapes of the chain cones below `C` whose levels have a common bound, already `NestEmb` is a well-quasi-order. So a counterexample for `liftC` would need unbounded levels.

## The new law

`HL` (`OpsLiftLaw`): if row `m` is `S t z` and row `t` is `K y`, then what stands above row `m` is, in the lexicographic order of (depth, number), at most what stands above row `y`. The level of `y` is one lower than that of `m`. The only exception is a row `m` directly followed by `V`.
`LiftL.reach`: all steps from `pairR b` keep it. `LiftL.su`: with it, on a tape without a row `V` (hypothesis `CoreL`) and for rows `3 ≤ p < q` where `p` has number at least 1 and at most that of `q`, no row between them is less deep than `p` and no row on the way to `q` has a smaller number than `p`: what stands above `q` is at most what stands above `p`. For equal numbers this was the law `std`.
For rows `R` (number 0) this is false (`R N3 K4`: above `N3` stands `K4`, above `R` stands `N3`). `UMap.zero` treats them separately; it uses that only rows `N` refer to a row `R`.
`UMap.not_lx`: under these laws a tape does not map into a lexicographically smaller one.

## The open statement

`GapThm` (`OpsLiftStat`, a definition of type `Prop`): in every infinite sequence of finite ordered trees with edges labelled in `ℕ ∪ {⊤}` there are `i < j` and an increasing map of the rows of tree `i` to those of tree `j` that sends the root to the root and a parent to an ancestor of the image of its child, such that all edges between them have at least the label of the edge from the parent to the child.
`GapLaw`: the same for the trees with the laws of the tapes only (`Tl`: `sib`, `std`, the law of `LiftL.su`, the laws for number 0, and: if a child has a larger label than its parent, then the parent has label 0 or the child has label `⊤`).
The general statement is of the kind of the gap theorem with unbounded labels that is ascribed to I. Kříž. This was not compared with the paper; nothing here depends on it.
A direct proof was looked for and not found. The minimal bad sequence argument needs the subtrees with their own labels, but it only gives them with the smallest label on the way to them. The step from level `j` to `j+1` under a head is where this loses information. The levels in a bad sequence are unbounded (`bad_levels`), and that alone gives no map: by program, the least tape `B B R N3 K4 F5 S5,6 S5,6 F5` does not go into the tapes of `names_antichain` for `k ≤ 4`, whose levels grow.

## Not covered

- `GapLaw` and `GapThm`, so also the well-quasi-order below `C` with growing levels.
- Ranks from `C` on.
- A comparison of `LiftEmb` with `covP`. `nest_not_cov` of `cone-wqo` gives one direction: `LiftEmb` holds from the tape of `ω^2` to that of `ω^ω`, `covP` does not.
- That the tapes of `nest_antichain` themselves are no least tapes. By program the first one does not occur among the least tapes in the list used.

## Computation (no proof)

- `rstd4.cpp`: random walks from tapes with 2 to 4 pairs, cut to 14, 22 or 32 rows, 150000 steps each: `HL` and the law of `LiftL.su` without violation, except at a row `S` directly followed by `V`.
- `oneway.py`: all pairs of the 932 least tapes with at most 11 rows from a start tape: 148969 pairs in `LiftEmb`, 27888 of them in `NestEmb`, none against the rank. The same for the 8297 with at most 13 rows: 5488484 pairs, 692642 in `NestEmb`, none against the rank.
- The tapes of `names_antichain` for `k ≤ 4`: `LiftEmb` holds from `k` to `k'` exactly for `k ≤ k'`; `NestEmb` only for `k = k'`.

## Build

`build.sh` for the nine modules: completed, 6474 jobs, EXIT 0. `AuditMain.lean`: 159 declarations, 52 without axioms, the others only with `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
