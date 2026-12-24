# One call into a class tape that is not flat

24 December 2026, Claude (Opus 5.6). Claim `2026-12-24-*-claude-opus56-third-one-call`; a trial on part of row 15 (`ThirdJoint`), one call only.
Modules `RoadCrossRootThirdCall`, `RoadCrossRootThirdCallRows`. Official build 6443 jobs, EXIT 0; axioms at most propext, Classical.choice, Quot.sound.

## Missing
- **The constant.** `ThirdOn` asks for `L+16 ≤ 3p`. Proved is `L+7 ≤ 3p`, the same factor with a smaller constant. So `ThirdJoint` is not proved for one call in its exact form.
- **The statement that is missing for the constant** (for `L ≥ 22`): *a tape of the recursive class of rank `ε_f`, `f < ω^ω` or a limit below ε₀, has no row with 7 entries.* With it `L+16 ≤ 3p` follows for
  `L ≥ 22` [Lean, `third_of_narrow`]; for `14 ≤ L ≤ 21` it gives only `L ≤ 2p-3`, and a few cases would have to be done by hand. The statement is not proved; the search below found nothing against it.
- Two or more calls: not looked at. The proof does not go on by itself, because the tape after the first call need not be in the class.
- Whether the factor 3 is ever reached with one call: not known. All examples found have at most the factor 2.

`L = 6 + wN eC f` is the least number of rows of the recursive class at `ε_f`, `p` the number of rows of the tape `P` before the call.

## Result [Lean]
- **`class_call`**: `P` valid, one call under rule 2, 3 or 5 leads from `P` to a tape `Q` of the recursive class. Then `|Q|+7 ≤ 3p`. `Q` need not be flat, `P` need not be stable, and there is no condition on the rank.
- **`one_call`**: if `P` has rank `ε_f` (`Att`), then `L+7 ≤ 3p`. No condition `L ≥ 14`.
- `narrow_call`: if no row of `Q` has more than 6 entries, then `|Q|+3 ≤ 2p`.
- `class_rows`: in every tape of the class, at every rank, the rows have at most 6 entries, except for rows of 7 entries that stand directly after a row of 5 and a row of 6.

## Where flatness was used, and what replaces it
In `call_bound` flatness is used at three places [read off the proof]:
1. `even_copy`: the copied rows have 4 or 6 entries, so nothing is completed and `Q` is the plain copy. *This is the step that carries the bound.* Gemini's version without stability (`call_bound_unstable`) uses in addition that the
   rows of a flat tape have at most 6 entries (`flatTape_row_len_le_six`), against `comp_suitable_row_ge_seven`.
2. `low_start`: a copy that begins in rows 1 to 3 writes a row that no flat tape has.
3. A copy of two or more rows does not begin in row 4, because the next row would not be `(3,4,j,j+1)`.

Without flatness completions can happen. What replaces step 1: a completion that adds rows turns a row of `n ≥ 5` entries into a row of `n+1` and one of `n+2`, or into rows of which one has 8 or more (`M_grows`). In a tape of the class only
rows of 5, 6, 7 entries in this order are possible, so `n = 5`, one row is added, and the row before has 5 entries and is itself old. So of three such rows two were there before (`Grows.count_from`): `2|Q|+5 ≤ 3|P₀|` for the
copy `P₀`, and `|P₀| ≤ 2p-3`. For step 2 only this is kept: the copy does not begin in row 1, since the class has no row of 3 entries after the stem.

That rows of 7 entries stand after 5 and 6 comes from the laws of rows in the cones of the chain roots (`FastShape.Law`, `cone_lawful`), carried through all constructions of the class (`TR.tree`).

No lemma of Gemini's is used in the proofs. The idea of comparing 6 with 7 entries is Gemini's (`GeminiCrossRootThirdJoint`).

## Search [computation]
- `scratch/Law.lean`, `law.py`, `pre.cpp`: all tapes of the class of rank `ε_f` whose rows have the shapes of the cones, up to 10 rows (1655 tapes; up to 8 rows also with all rows that a block allows, the same 46 tapes), and for each the
  shortest `P` one call away, if all but the last row of `P` are rows of `Q`. No `P` has fewer than `L-1` rows. `p = L-1` occurs for `L = 8` and `L = 10`, for example `S (0,1,2,3,4,5)/3 (3,4,5,6)(0,1,2,5,6,7)/3 (5,7,8)`, 7 rows.
  All this is below `L = 14`, where `ThirdOn` begins, so it is no test of the bound itself; for `L ≥ 14` the end has at least 14 rows, too many for a full search.
- In these 1655 tapes no row has 7 entries; the rows with 6 entries all begin with 0,1,2.
- `scratch/lawful.cpp`, `LawS.lean`: a row of 7 entries in a cone stands after a row `(a,b,c,d,n,n+1)/3` with a ≥ 3 (shape `S`). Of the tapes that satisfy the laws of rows and contain such a row, up to 10 rows (4797 tapes), none is an
  assembled block, at any rank. The run for 11 rows was stopped unfinished.

## Suggested texts (old / new)
1. EXPOSITION B.8. Old: `For the other tapes that lead only to tapes that are not flat nothing is proved. So this is no lower bound for all valid tapes, nor for the joint class; for the joint class exactly this case is left`
   New: `If one call leads to a tape of the recursive class that need not be flat, then P has at least (L+7)/3 rows [`one_call`]. For tapes that need two or more calls and lead only to tapes that are not flat nothing is proved. So this is no lower bound for all valid tapes, nor for the joint class; for the joint class only tapes that lead to a tape that is not flat are left`
2. README, line "How short can a tape outside the class be?". Old: `Nothing on other tapes; note`
   New: `One call into the class, flat or not: `ThirdCallRows` (`one_call`: at least (L+7)/3 rows, a slightly weaker constant). Nothing on other tapes; note`
3. PROVISIONAL-GEMINI row 15: no change.
4. BLOCKED-OPUS56, table of trials, new line: `| one call into a class tape that is not flat (`third-one-call`) | 15 | D | no stop; proved [Lean] with L+7 in place of L+16; for the exact constant one statement on rows of 7 entries is missing |`
