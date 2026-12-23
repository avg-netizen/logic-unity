# Open points as statements in Lean, and an audit of eps-seq-2 and natural-sum

New modules: `RoadCrossRootMainOpen` (imports `RoadCrossRootMain`), `RoadCrossRootWqoOpen` (sequences at epsilon numbers). Namespace `RoadCrossRoot.Open`. No open point was attempted.

## Audit of 4bb1f49 and b7c147f

The Lean statements of both lanes say what they should. Corrected in the texts:
1. The fixed points were listed as open. At `ζ_0`, `ζ_1`, `ζ_2` the sequences follow from the lane's own theorems: `fs_fixed_three`.
2. Title of the note of eps-seq-2: wider than what is proved. The range above `C` of `fix_between` was missing from the open list.
3. `fs_indec` was stated without "limit"; for `u = 1` the sentence was false (`1[n] = 0`).

`eps_rule_iff`: `x < ζ_0`, `x = c+ω^e` with `ω^e ∣ c` and `e ≠ 0`; true or false for all `n` alike. `play_greatest`: tapes of chain cones, only rule 3 raises the counter, every `k`. `pair_call`: calls of smaller rank, tapes in cones of roots. `pair_drop`: such calls on all ranked tapes. `pair_all`: all rules, rank counted along all rules (`accR`), not `HasRankRaw`.
That the greatest counter is reached by always moving a tape with the least last part is in the proof of `play_max`, not in its statement.

## Statements and what is known

| Point | Statement | Known case | Relations |
|---|---|---|---|
| main question | `MainQuestion` | `named_known`, `ordK_known`: `nameCl tabS`, as `run` of the program; that it is `Partrec` was proved later: `names_named` in `RoadCrossRootMainComp` | implies `NamesA`, this implies `NamesC`; `names_iff` (budgets); `names_trivial`: true without `Partrec` |
| ranks | `AllRanked`, `RankTest` | `ranked_ordA`, `ranked_three`, `allRanked_measure` (hypothesis: a normal measure) | `AllRanked` implies `RankTest`, `FourRanked`, `SearchEnds` |
| outside the classes | `FourRanked`, `FourExact`, `SearchEnds` | `search_known`, `search_right` | `fourExact_iff`: 14 listed tapes |
| comparison | `CompareC`, `CompareA` | `compare_ordP`, `compare_named`, `compare_ordK`, `compare_ordW` | `compareC_iff` |
| `RestK` | `RestDecided` | `rest_known`: no limit case, by definition; `rest_some` | |
| blocks | `BlocksAbove` | `blocks_desc`, `blocks_chain` | |
| depth | `DepthByRows`, `DepthByTape` | | the first implies the second; `depth_trivial` without `Computable` |
| least rows | `LeastAll`, `LeastJoint`, `LeastEps0`, `JointEps0`, `ThirdAll`, `ThirdJoint` | `least_class`, `least_cone`, `third_calls`, `third_class`, `least_low` | `leastEps0_iff`; `LeastEps0` implies `JointEps0`; `ThirdAll` implies `ThirdJoint` |
| sequences | `SuccAll`, `BasesBelow`, `FixedBelow` | `succ_low`, `succ_up`, `bases_known`, `fs_fixed_three`, `fixed_known`, `core_entries` | `BasesBelow.succ` |

- `BasesBelow` for all fixed points below H would be false: `no_base_core`.
- `ζ_0[n]` is `tower N`. The tape closed over `rootZero` has the rank `ζ_0` too, but its calls have one letter more, and it is in no chain cone (`closed_out`).

## Not covered

- Without an exact statement: running time as a number of steps; "a formula" for the sequence at `C`; the ranks (not only their existence) of the four tapes of `out4`.
- `DepthByRows`, `DepthByTape` ask for a computable bound; if all valid tapes have ranks, a search gives one: `depth_ranked` in `RoadCrossRootMainComp` (lane `computable`).
- `LeastAll` does not imply `LeastJoint`, as far as is shown here. No relation between `MainQuestion` and the other points was looked for beyond the table.
- `RoadCrossRootMain` does not import the new modules, and at that commit could not import `RoadCrossRootWqoOpen`: `RoadCrossRootUniqTall` and `RoadCrossRootWqoFseg` both declared `Calc.Gen.LastTerm`. Since lane `computable` the second one is called `LastPow`, and `Main`, `MainOpen`, `WqoOpen` can be imported together.

Build: `scratch/build.sum` (6512 jobs, EXIT 0). `scratch/AxMain.lean`, `scratch/AxWqo.lean`: 82 and 18 declarations, only `propext`, `Classical.choice`, `Quot.sound`.
