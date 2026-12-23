# plain-terms: the definitions of the exposition in Lean, as worded

Continues `plain-rank`. Six modules in namespace `LogicUnity.CrossRepo.RoadCrossRoot.Plain`; build 6415 jobs, EXIT 0; 50 theorems audited, only propext, Classical.choice, Quot.sound (`scratch/build-summary.log`). No new class. [Lean] for everything named here.

**Proved.**
- `RoadCrossRootPlainOps`: `Stable`, `Isolated`, `sum`, `pointer` as worded. `stable_iff` (valid tapes), `stable_self` (the appended rows can be left out), `isolated_iff`, `sum_eq`, `pointer_eq`; **`sum_rank`**, **`pointer_rank`**.
- `RoadCrossRootPlainNames`: jumps J_n, `T n`, `Move`, `Names`, `Reached`, `H`. `T_eq`, `reached_iff`, `names_eq`, `H_lub`, **`names_iff`** (`named_iff` in these terms).
- `RoadCrossRootPlainLevels`: the clauses for G[p,q] (G normal, G(0) > 0) and for F_n have exactly one solution (`sec_levels`, `levels_unique`, `stages_exist`, `stages_eq`); `T_first`: the rank of T_n is the first value of F_(n+1) above C.
- `RoadCrossRootPlainBlocks`: `place`, `Assembled` (eight clauses), `Joint K` (six clauses, K a class of blocks). **`assembled_iff`** (same ranks), **`joint_iff : Joint TreeBase P ↔ OrdZ P`**, **`joint_answer`** (P in the class: one term for all large k, and its value is the only `PlainRank`), `joint_right` (every answer is right).
- `RoadCrossRootPlainTrees`: over the syntax `Tr`, `Sp`, `Wd` of the library, the rows of the jump and of each constructor in plain operations (`step_ins`, `rows_*`), the amounts as ordinals (`amount_*`), parts for another jump (`other_none`, `other_eps`, `other_ins`), when a composite has a description and its rank (`row_isSome`, `row_rank`), `class_answer`.
- `RoadCrossRootPlainLeaves`: `leaf_iff` (a leaf given by its rows is read by `describe`, or is an assembled block with an epsilon number as rank), `small_iff` (small blocks = assembled blocks of rank below ε₀). They rest on `Gen.expo_assembled`, which was there.

**Text.** `EXPOSITION.md`: "G(0) > 0" added (the clauses fail without it); sections on placing, jumps, trees, a table of words with rows and amounts, several jumps, descriptions of composites, canonical forms of words; assembled blocks and T_n defined. `README.md`: four rows.

**Not covered.** (Since 5eaadc6 the two kinds of leaves and the classes `OrdP`, `OrdK`, `OrdC` are defined in the text and in Lean: `../plain-classes/NOTE.md`.)
- The recursive class has no second definition of its own: `Joint` takes `TreeBase`, and `PlainTrees` states properties of the library's trees. Not defined in the text: the leaves read by `describe` and the leaves `src`; the condition for well-formed descriptions is only mentioned.
- The variant `Tr.big` is described in words, without a theorem in plain terms. The cut of `mk` is described in words, and the exact condition is `Wd.dS`.
- The canonical form of words is described after `Co`, `Rw_iff`, without a new theorem.
- `OrdK`, `OrdP`, `OrdC` and section 5 are not restated.
