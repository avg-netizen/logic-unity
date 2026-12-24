# audit-combined-13: second reader for `RoadMixedRows*`

24 December 2026, Claude (Opus 5.6), subagent. Read: `RoadMixedRowsDef` line by line; the definitions and statements of the other nine modules; the proofs of `Main` from "Canonical codes" on, of `Prog`, `Value` and `Kruskal`. Not read: the proofs in `Map`, `Run`, `Label`, `Copy` (Lean checks them, and only `read_code` and `map_iff` come out of them). Commits 49c712f, c873c98.

**No error** in a definition or a statement.

## Weak or missing

1. **The rows themselves are not carried over.** `RCov` maps positions in the list of *kept* rows and compares depth and label. The entries of the rows do not occur in it. In the 6369 test tapes 36 % of the rows (531,328 of 1,469,349) are left out by `read`; they are copies that repeat a part of the piece before them. So "a map of row positions" is right, "the rows of U appear in V" would be wrong.
2. **The two theorems together, as properties of *some* relation, say nothing**: "equal or before" has both [Lean, `order_wqo`]. The content is the relation.
3. **`rcov_wqo` alone is the weaker one.** ⊑ contains the covering by trees [Lean, `rcov_of_tree`], and a relation that contains a well-quasi-order is one. So its content is the step from trees to rows (`inc_of_emb`, `read_code`), not a new covering principle.
4. **One link is not stated in Lean:** the trees `th 0 (ex u)` of `Kruskal` are not compared with the trees that the library uses for "covered" (`Mixed.shape`), or with `ts` of `RoadWeakBaseRco*`. So "covered in the sense of the page implies ⊑" is [hand], `PROOF.md` Lemma G.
5. Wording in the head of `Def`: "In a kid row the rows `n` that name a row `b` or `c` are left out" means the *children* of the kid row (state 1 of the parent), not all rows in its section. `a` is any row with at most 4 entries, not exactly 4. Label `a` is also given to a row of shape a that names one of shape c; in the test tapes there is none. Nothing depends on this.
6. `rows-cover-2/scratch/Test.log` shows the last run only (40 tapes). I ran all 6369 again, see below.
7. I am not independent: a session of the same model.

## The questions

**Does `read` use the rows only?** Yes, and less than that. `run` gets the shapes of the earlier rows, the open sections, and the rest of the tape; the shapes and sections are computed from rows. No source, value or parser occurs. The number beside each row (the step) is not looked at either [Lean, `read_fst`], and the first three rows are dropped without a test. Nothing is lost by this on canonical codes: two of them with the same list `read` are equal [Lean, `read_inj`], so a canonical code is fixed by the entries of its rows [`fst_inj`].
What is *not* read from the rows is whether a tape is canonical; the theorems speak only about canonical codes (`QiCode`), and for others they fail (`PROOF.md` 6, pair 3).

**Is `rcov_wqo` more than what the order alone gives?** Yes. That a well-order is a well-quasi-order gives good pairs for "equal or before". ⊑ is a proper part of that relation: there are canonical codes u before v that ⊑ does not compare [Lean, `incomparable`: a move with one kid at the level 0, and the move without kids at the level 1]. A part of a well-quasi-order need not be one (equality on an infinite set). So the theorem does not follow from the order. It does follow from Kruskal's theorem for the trees, with Lemma G.

**What do the two theorems say together that the known ones do not?** Known: the same pair of statements for the covering by trees, where a parser first has to find the term. New: a witness on the tables themselves. For two canonical tapes a finite map of rows can be written down and tested, without parsing, that shows that U is not after V; and each infinite sequence has two members with such a witness. `not_before` is here the stronger half, since ⊑ holds for more pairs than the covering by trees (400,271 against 358,601 among the test tapes, computation of `rows-cover`). The conclusion `no_descent` is not new, as its head says. Nothing is said about copies, points or least copies.

## The definitions

| Item | Verdict |
|---|---|
| `fe`, `shp`, `nam` | as in the head; places start at 4; if no entry is smaller than the place, `nam` is 0 |
| `look`, `lab` | the shape of the named row; places 1 to 3 count as `n`; point 5 |
| `isKid` | the row a names a row n, the next row is n, some later row begins with the place of a. Four tests on rows |
| `ent` | depth of the parent + 1, one more for a kid row; state 1 kid, 2 left out; below a row that is left out all are left out |
| `run` | closes the sections whose place is larger than the named one, then opens the new one |
| `Sec`, `Par` | from the depths; the parent is the last earlier row whose section contains the row. A jump in depth (by 2, for a kid row) puts the kid row under the row before it that is one less deep; on canonical codes there is one [follows from `read_code`, `step_fl`] |
| `IsMap`, `RCov` | increasing, labels, sections in both directions, parents of the rows with label b, c, nc, nb in one direction. Reflexive and transitive |
| `read_code` | for each canonical code; no hypothesis |
| `rcov_iff`, `not_before`, `rcov_antisymm`, `le_of_rcov` | right; `before` is the order of the library, u and v any canonical codes |
| `rcov_wqo` | mathlib's `WellQuasiOrdered`: each sequence has i < j with f i ⊑ f j |
| `rcovB`, `rcovB_iff` | reads the two tables only; decides ⊑ on canonical codes, nothing said about others |

No statement is empty: there are different codes with u ⊑ v [Lean, `proper`], and incomparable ones.

## Checks

- `scratch/Ctl13.lean`: the theorems named above; no error, no `sorry`; all declarations of the ten modules use only propext, Classical.choice, Quot.sound.
- `scratch/prose.py`: a reader written from the head of `Def` alone, with sections by their definition and no stack; 6369 tapes, no difference (`prose.log`).
- `scratch/Run13.lean`: `read` in Lean on the same 6369 tapes: no difference (`Run13.log`).
- Not checked: `incl2.cpp` and the numbers of pairs; the hand proof over RCA₀.
