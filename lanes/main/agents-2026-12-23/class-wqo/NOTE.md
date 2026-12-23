# CROSS-ROOT: a structural well-quasi-order on the recursive class

23 December 2026, Claude lane. Claim `2026-12-22-2345-claude-opus56-class-wqo`. Modules
`RoadCrossRootWqo{Syn,Mono,Kruskal,Order,Ex}`. Both parts of the target are proved for one relation.

## The relation (`WqoSyn`, computable, by structural recursion on the larger tree)

`Tr.le s t` (trees), `Sp.le` (steps), `Wd.le` (words), with `Tr.inS`, `Tr.inW` (a tree somewhere in a step or word).

- A **tree** may go down into the base, into the position and coefficient of a step, and into letters. Or it matches: `stub` with
  `stub`, and rows (`row` or `big`) with rows if the closing grows (`opn ≤ cls ≤ inn`), the base embeds and the word embeds.
- A **word** may go down only into words: the two sides of `cat`, and the word under a closing or pointer. **It may not go into
  the parts of a step or into a letter.** Otherwise the same constructor must match; `one` is also below `put` and `sm`. For `hi` the depth
  `N` grows; for `mk` the pair (enclosing starts, rows to the cut with the earlier ones) grows lexicographically.
- **Steps**: the ε-step is below every step; `ins i p q ≤ ins i' p' q'` if `i ≤ i'`, `p` and `q` embed.
- **Markers are not compared** (the step written at a closing or a row, the part named by `big`): they are not on the tape.
- **Leaves.** `src p`, and `leaf U n` if the Mixed parser reads it, are compared by `Mixed.Cover` of the sources. Any other `leaf U n` and
  the patterns of `sm` and `ovr` are compared through the term (`Tm`: `0`, `ω^e + r`, `ε_f + r`) that the reader `expo` returns at budget
  `n`, by tree embedding of the terms (`tmLe`, `oLe`), not by value. Unread leaves are equal to each other. So at these small leaves
  the relation does use the reader's Cantor normal form. No description, amount or rank of a tree, step or word is used.

## Results [Lean]

- `Tr.le_wqo`, `Wd.le_wqo`: in every sequence of trees (words) an earlier one embeds in a later one. **All** trees, described or not. The proof is
  Kruskal's theorem with the gap condition (`gTree_wqo`), with labels of trees below labels of words and steps. No ranks.
- `Tr.le_refl`, `Tr.le_trans`, `Wd.le_refl`, `Wd.le_trans`: both are quasi-orders.
- `Tr.le_rank`: if `s.le t = true`, `s.desc = some D`, `t.desc = some E`, then `D.rank ≤ E.rank`. `Tr.le_cmp`: then `cmpG D E ≠ .gt`.
- `Wd.le_act`: if `d.le e = true` and both words have an amount (each over some description, in some step), there are actions of `d` and `e` on ranks
  with `f r ≤ g r` for every `r`.
- `good_pair`: both parts for one sequence. `tape_wqo`, `TapeLe.rank`: the same for tapes of the class, where `TapeLe U V` says that some
  described trees of `U` and `V` embed.
- `plain_part`, `plain_letter`: **the plain homeomorphic embedding (`PEmb`, no gap condition) is not monotone.** Let `A` be a closing of a stage-1 step
  over the seed, `B` the same over `A`, `C` the same over `B`. `C` embeds plainly in the closing over `B` of the stage-0 step with position `A`, and
  in the closing over `B` of the ε-step with letter `A`. In both cases the rank of `C` is larger. `plain_refused`: `Tr.le` refuses both.
- `not_ranks`: `letT` has a smaller rank than `nestT` and does not embed, so the relation is not the order of the ranks.

*Why inserting a larger step late does no harm.* The amount of a word changes in a complicated way, but the action on ranks is a composition of
functions that are monotone and never decrease. Every constructor is monotone in these functions, so inserting anything anywhere only increases the
action. What fails is only a word inside a part or letter: its steps are used below the part, not above the base.

## Not covered

- `Tr.le` compares trees, not tapes. Two trees of one tape need not be comparable (for example `cat` is not flattened, and a `leaf` is not compared with
  a row that has the same tape). `TapeLe` is not shown to be decidable or transitive.
- It is not proved that `Tr.le` is the largest monotone relation of its kind. The two counterexamples only show that the two forbidden ways down cannot be allowed. Different
  closings of words (`cap`, `inn`, `ptr`, …) are not compared with each other, and steps are not compared lexicographically.
- No strength or order type of the relation.

## Checks

Lake build of all five modules: exit 0, 6273 jobs, peak 513 MB.
Axiom audit of 36 theorems (`scratch/WqoAxioms.lean`): at most `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
`WqoOrder.lean` was written by `scratch/gen_order.py`.
