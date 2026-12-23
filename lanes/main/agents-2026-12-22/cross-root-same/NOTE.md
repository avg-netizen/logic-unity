# CROSS-ROOT: words and closings between rows to one cut

22 December 2026, Claude lane. Claim `2026-12-22-2252-claude-opus56-same-cut-words`. Modules
`RoadCrossRootSame{Law,Ex}`; `RoadCrossRootTree{Syn,Read,Fast,All}` extended.

## Result [Lean]

- `Moves.same`: take a word with a cut inside `d` different closed starts (`d ≥ 1`). After it come any
  *posts*, in any order: a word, a row to the cut, or a row to an enclosing start. Then come `v+1` more rows to the cut. Let
  `h` be the action of everything before those last rows. The whole acts as `ω^E` closings of `h`, where
  `E = ω^…^ω^m` with `d` powers and `m` counts **all** rows to the cut, the earlier ones included. The words
  between do not enter `E`; they only enter `h`.
- `Moves.same` also proves that `h` is above every word used: levels, items, first word, posts
  (`SD`, `Keep`, `above_posts`).
- The class: a path may now go on through an earlier marked word (`Dir.s`). `Wd.dS` gives the depth and the
  number of earlier rows, `Wd.markS` turns such a word into levels and posts. Words after the rows, a closing of
  the whole, and rows to the cut can alternate without a bound.
- Reading: `rdT` with `rdT_tree` (sound) and `rdT_complete` (finds every such word). `treeD_iff`, `every_row`,
  `every_cut`, `TreeBase.found`, `canonG_iff` hold for the extended class.
- `mk_mk`: rows with nothing between are the same tape as before.
- Examples: `same_eq` (a word or a closing between two rows does not change the order type there), `same_lt` (the
  earlier row does count).

## Timings of the fast reader [computation]

sameC 0.4 s, sameT 2.2 s, sameL (86 rows) 35 s; the earlier examples are unchanged up to noise. `treeF` is a
search aid without a completeness theorem; its first version here missed sameT and sameL, which is fixed.

## Not covered

- Between the rows to the cut the class has words and closings of the whole word. Rows to the *intermediate*
  enclosing starts are in the law (`Post`), but have no constructor.
- Rows that alternate between two different cuts.
- Cuts inside the words of `ptr`, `ovr`, `inn`, `nst`, `hi`, or a different cut inside a marked word.
- No bound for the running time or the leaf budget; no statement on canonical tapes in general.

## Checks

Lake build exit 0 (6265 jobs, peak 692 MB). Axiom audit 21/21: only `propext`, `Classical.choice`, `Quot.sound`.

## Dropping a word between the rows [Lean] (`RoadCrossRootSameDrop`)

After `u+1` rows to a cut comes a word `x`, then `v+1` more rows to the same cut. Let `A` be the amount of the whole
without `x`, that is of `u+v+2` rows in a row.

- `drop_word`: the amount with `x` equals `A` **if and only if** the amount of `x` is below `A`.
- `drop_cap`: a closing of the whole between the rows never counts.
- `drop_word_row`, `drop_cap_row`: then the tapes have the same description over every described base.
- `keep_lt`: an example where the word counts (it carries a row to a cut at depth two).

## One constructor for all pointers [Lean] (`RoadCrossRootSameNorm`)

`Wd.norm` writes the older constructors `ptr`, `nst`, `hi` as the marked cut `mk`. `one_pointer`: every described word has the
same rows as a described word without the three. `norm_again`: so more rows to the same cut may follow those pointers as well.
This settles cuts of `ptr`, `nst`, `hi` words that are the pointer's **own** cut; a different cut inside them stays open. `norm_inc`
says that the amounts agree where both words have one; that the rewritten word always has one is not proved here.

Lake build exit 0 (6267 jobs). Axiom audit 15/15 for these two modules.

## The order over one word [Lean] (`RoadCrossRootSameOrder`)

- `mix_amount`, `mix_row`: any mixture of closings of the whole and rows to one cut that ends with a row has the
  amount, and over every base the description, of the same number of rows without the closings.
- `mk_lt_iff`, `row_lt_iff`: for two cuts of one word, each inside at least one closed word, the amounts and
  the ranks of the tapes are ordered by the number of enclosing starts first, then by the number of rows to the
  cut (earlier ones included). `rpN_lt_iff` is the statement on exponents.
- `row_rank`: the rank of a tape that ends with a described word, from the base and the amount.

Lake build exit 0 (6268 jobs). Axiom audit 9/9.

## Rows back to an enclosing start [Lean] (`RoadCrossRootSameBack`)

`Moves.back`: a word with a cut inside `n+1` closed starts, any posts, `v+1` rows to the cut, then one row to the
enclosing start number `t`. The action is an exact power of the action `h` before the rows, with exponent `bkO n t y`,
`y = ω^m`, `m` all rows to the cut: `y·ω` under `n` powers for `t = 0`; every step outwards replaces `y` by `ω^y` and `n` by `n-1`;
at the outermost start it is `y+1`. `back_between`: for `1 ≤ t ≤ n+1` it lies strictly between no further row and
one more row to the cut.

## Any sequence of rows and words [Lean] (`RoadCrossRootSamePlan`)

`Moves.every`: the same word with posts, a row to the cut, then **any** words and rows in any order, and a last row to a start
`t ≤ n`. The action is an exact power of `h`; the exponent (`plO`) is computed start by start from the cut
outwards: count the rows to this start up to the last one (`k` rows multiply by `ω^k`), then take `ω^` and go to the next start with what follows.
Words do not enter the exponent. `plan_exists`: every such sequence has this form.

*Reason:* upper and lower bounds meet after each row to the current start (`phase`), and this survives the step outwards.

**Hypotheses and limits.** The words after the first row to the cut must not be above `h` (words before it are free).
Rows to the outermost start at the end are ordinary closings. Both results are laws: the class has no constructor for rows to
intermediate starts, so its reader does not cover them.

Lake builds exit 0 (6269 and 6270 jobs). Axiom audit 16/16 for these two modules.

## The exponent as a computable notation [Lean] (`RoadCrossRootSameExp`)

- `exN n l y`: from the number of enclosing starts (`n+1`), the list `l` of row targets and the exponent `y` so far, a notation
  below `ε₀`. `exN_plan`: its value is the exponent of the law. `Moves.every_exp`: the law with it; words between the
  rows do not enter.
- `Moves.all_rows`: for **every** list of rows whose first one goes to the cut the action is `h` to the power `exN … + u`, where
  `u` is the number of rows to the outermost start at the very end.
- `every_cmp`: comparing two notations bounds one action by the other. It gives `≤`; strictness of the actions is not claimed.
- `exN_chain`, `exN_facts` [computation in the kernel]: with three enclosing starts, a row to the second start < to the first < twice
  the first < one more row to the cut; a row to the first start directly before a row to the cut does not count.

`exN` alone must not be used for a list that ends with a row to the outermost start; `all_rows` splits those off.

Lake build exit 0 (6271 jobs). Axiom audit 11/11.

## Ranks of the tapes [Lean] (`RoadCrossRootSameRank`)

- `rows_rank`: over a described base, a described word with a cut (with or without earlier rows to it), then **any** list of rows whose first one
  goes to the cut. The rank is `G(offset + c·ω^E)`: `G` the normal function of the step, `c` the amount of the word,
  `E = rowE n z r` a computed notation from the number of enclosing starts, the earlier rows and the targets.
- `rows_lt_iff`: over the same base and word the ranks are ordered **exactly** as the exponents, so `NONote.cmp` decides the order.
- `rowE_chain` [computation in the kernel]: a strictly increasing chain of nine lists with three enclosing starts.

So the ranks are known although the class has no constructor for rows to intermediate starts. Not given: a reader that finds the word and
the starts in a raw tape of this kind, and words between such rows at the level of ranks (the law `Moves.every_exp` has them).

Lake build exit 0 (6272 jobs). Axiom audit 5/5.

## The order is lexicographic [Lean] (`RoadCrossRootSameLex`)

`cvN n r` counts, in a list of rows `r`: the rows to the cut; after the last of them the rows to the first start; after the last of
these the rows to the next start; and so on, with the rows to the outermost start at the end. `rowE_lt_iff`: two lists after the
same word (same number of earlier rows) are ordered **exactly** as these counts, lexicographically from the cut outwards. With `rows_lt_iff` this is
the order of the ranks. In particular a row to an outer start before a later row further in never counts.

Lake build exit 0 (6273 jobs), together with the older example modules. Axiom audit 5/5.

## Two cuts of one word [Lean] (`RoadCrossRootSameTwo`)

- `rowE_order`: two cuts, each with its earlier rows and any list of rows. The exponents compare by the number of enclosing
  starts first; if equal, lexicographically by the counts `cvN`, with the earlier rows added to the count for the cut. This contains
  `mk_lt_iff` on the level of exponents and extends it to rows to any start.
- `rowE_cuts`: for rows to the cut only, the computed exponent is that of the constructor `mk`, so both descriptions agree.

Lake build exit 0 (6274 jobs). Axiom audit 6/6.

## The class without `ptr`, `nst`, `hi` [Lean] (`RoadCrossRootSamePlain`)

- `plain_top`: a word of small steps without these constructors gets an amount by marking its closings anew, and the constructors
  do not come back.
- `plain_amount`: every described word has, over every description that bounds its parts and letters, a word without the three
  constructors with the same rows **and** an amount. This was missing in `one_pointer`.
- `plain_row`: every closed row over a described base (hypotheses as in `every_row`) is the tape of a described tree whose last word is free of them.
- `norm_trees`, `norm_shut`: the rewriting keeps parts, letters and closedness. `plain_rank`: same rows, same rank.

Not covered: only the **last** word of the tree is made plain; words inside the base, the parts and the letters are left as they are. For
those one would first need that the words of every described tree satisfy `FineW`, which an amount alone does not give.

Lake build exit 0 (6268 jobs). Axiom audit 6/6. Sources in `../cross-root-plain/scratch/`.

## The shortest list of rows [Lean] (`RoadCrossRootSameShort`)

`canon n r` writes the counts `cvN n r` out again as a list of rows (computable).

- `canon_sub`: it arises from `r` by deleting rows. `rowE_canon`: the exponent stays the same.
- `rowE_eq_iff`: two lists after the same word have equal exponents exactly if their reduced lists agree.
- `canon_short`: every list with the same exponent contains the reduced list, and is equal to it if it is not longer. So the reduced list is
  the only shortest one.
- `canon_iff`: the reduced lists are exactly the sorted ones with targets up to the outermost start.
- `rows_short`: over a described base and word, two tapes of `rows_rank` have the same rank exactly if the reduced lists agree.

Shortest is meant among lists of rows after the **same** word and a row to the cut, not among all tapes of this rank.

Lake build exit 0 (6275 jobs). Axiom audit 8/8. Sources in `../cross-root-plain/scratch/`.
