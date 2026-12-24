# Second reading of `mixed-closed`

Commit e2204a2, modules `RoadMixedDse{Tab,Charts,Dia,Clo,Pts}`. Reader: Claude (Opus 5.6), another session of the same model. I read all definitions and statements, not every proof line. Whether closed patterns have least copies was not touched, not by computation either (row 11).

## 1. Errors and gaps

**No error in Lean.** Five points in the texts, sent to the author:

1. **The paragraph for the user says too much about Mixed.** "We now know that a table alone does not describe such a set completely" is proved for valid tapes in general (`valid_typesC_no`). For the tapes of Mixed it is open, as section 1.1 of the note itself says. The same slip is in section 3 ("The complete diagram is needed because …").
2. **The "complete" diagram is not all movements.** `SameRows` asks only rows with at least three points and an allowed step. The two sets of the counterexample, 0,2,3,5,6,7 and 1,2,3,4,6,7, have the same diagram and still differ: in the first, a word with critical name 0 sends 0 to 2 and 3 to 5; in the second, no word with critical name 1 sends 1 to 2 and 3 to 4 (`differ`). Rows with other steps are not seen either (`other_step`: 0,1,2,3 and 0,2,4,5). The note and the paragraph speak of all movements.
3. **"No tape and no word is mentioned" is not right.** A row holds if some word acts so. `Clo` uses the first two rows and the allowed steps of tapes.
4. **There is no closure operation.** 0,1,2,4 and 0,1,2,5 are closed, their union is not (`union_no`), and their intersection has only three points. The name 8 lies in the closed sets 0,1,2,8 and 4,5,6,8, so it has no least closed superset.
5. **Missing.** (a) Under total F the level with all valid tapes as patterns fails least copies already (`valid_not_least`, `RoadCrossRootMainBenchMixed`:90). (b) The definition is for all valid tapes; for Mixed there is none yet. (c) The embeddings of `cld` get no reason, but decision 7 asks for one.

The failure without closure does not depend on point 2. With all partial maps as diagram, 0,4,6,7 and 1,3,4,5 have the same diagram and no common lower copy [computed, `noclos.txt`]. So "every finite set is closed" fails for the finer description too, already with four points.

## 2. Definitions

| Definition | Says | Verdict |
|---|---|---|
| `Clo` | increasing, at least four points, the rows (0,1,2)/1 and (0,1,2,3)/1 hold, each later pair of neighbours ends a row that holds, with an allowed step | "Qi's condition for well-formed tapes, read on points" is fair: Definition 2.6 asks one row for each place, with last entries i, i+1. That the row holds comes from Definition 2.9 (realization). Its other condition, that the first three points are m-lined, is left out and should be named |
| `Asked`, `SameRows` | same length and the same answer for every row with ≥ 3 places and allowed step | right for tapes; not all movements (1.2) |
| `Level.TypesC` | `Types`, asked only of tuples that are copies | right; weaker than `Types` (`Types.typesC`) |
| `dia` | pattern = a list as example, copy = increasing tuple with the same rows | right |
| `cld` | `dia` for closed lists only | right. A pattern is an example, so "it occurs" says nothing, as the note states |
| `ptc` | rows realized by words in j on arbitrary points | right; on names it is the charts (`ptc_names`) |

**Is the level with charts as copies the right one for decision 7?** For the copies, yes: with the rank as only point any computable list of constants passes. For the patterns, no: with tapes as patterns `Types` fails, and for all valid tapes least copies fail under total F. So `cld`, with the same copies and other patterns, is the right form for the second way of decision 7. It is not yet a level of Mixed (1.5b).

## 3. Statements

All statements named in the assignment say what the note says, with three remarks.
- `charts_types_no` says that 0, …, n−1 is no copy. The failure of `Types` itself follows at once (`no_types` in `Aud.lean`).
- `raise_top` is the whole reason for `valid_typesC_no`: the last point can be moved up without limit, whatever the tape. The argument needs a second tape of equal length that holds only higher up; for Mixed none is known.
- `cld_typesC` and `cld_few` hold by construction for any family of sets that is recognized by the diagram. They do not speak for this particular closure.

**Finite facts rebuilt** with another program (`tab.c`, `facts.py`; Laver tables with 2⁸, 2¹¹ and 2¹⁴ elements, `facts.txt`):
- 0→2→3, 1→2→3 and 0→1→2→3 do not hold; these are the only rows that could end in 2, 3.
- The two sets have the same diagram (six rows). Of the 15 increasing tuples below both, none has it.
- Closed sets below 14: 18 with four points; six with five points, all 0,1,2,4,d with 8 ≤ d ≤ 13, only by the row (0,3,4).

Not rebuilt: the counts for "closed under least continuations" (36 and 28), because they ask for least copies of closed sets, in another sense of closed.

## 4. Is the reason for the closure independent of the wish?

**Partly.** Two reasons are given.
- *Qi's condition on tapes.* It is older than the question and was made for copying and ranks, not for least copies. This reason is independent of the theorem that is wanted.
- *Least copies fail without a closure, and with full closure the theorem is empty.* This is the wish itself. It shows that something is needed, not that this is right.

What speaks against it:
1. The definition was fixed after the small computations (the note says so). Decision 7 says "fixed beforehand". The computations were not on this closure's least copies, except below 14, where only the form 0,1,2,4,d occurs.
2. The condition comes from tapes, not from the embeddings: the start on one orbit and the allowed steps are conventions of Qi's notation. By `closed_iff`, "closed" is the same as "chart of some valid tape". So the calculus is independent of the theorem, but hardly "independently specified" with respect to tapes, and near to "lies in some copy", which decision 7 does not accept.
3. There is no least closed set around a given set (1.4). So "what restriction preserves" cannot be said by passing to a closure.
4. The last point is almost free: 0,1,2,d is closed for every d ≥ 4, and 0,1,2,4,d for every d ≥ 8.
5. The diagram leaves out movements (1.2) without a reason.

This is the same kind of doubt as for `rep S`, where the user judges. I recommend the same here: call it a proposal, not "fixed".

## 5. The paragraph for the user

Readable, but wrong in the two places of 1.1 and 1.2. It also names "row 11", which a reader outside does not know, and it does not say that the other requirements remain. New wording:

> **What a finished Mixed would have to prove, by the second way of decision 7.** The tapes of Mixed are finite tables. Each table describes finite sets of points that certain maps move in a prescribed way. For tables of the general kind we know that a table does not fix such a set completely: two sets can fit the same table and differ in another movement of the kind that tables speak about. For the tables of Mixed this is open. We therefore propose to describe a set by a longer list: for every movement of this kind, whether it occurs in the set or not. Three theorems would then be needed. First: among all sets with the same list there is one that is lowest at every place. Second: a description of the sets that belong to Mixed which has a reason of its own. A program can decide whether a set belongs to Mixed, but only by trying tables. The set does not show its table: each such set also fits a table outside Mixed, and there are two Mixed tables of different rank such that every set that fits the first also fits the second. We have no such description, and we do not know whether there is a natural one. Third: a statement of what remains true for parts of such sets. It cannot cover every finite set, because the points number 0, 2 and 3 never occur together in one. None of the three is proved. For Mixed the first leads to very large critical points whose exact sizes are not known, and there we stopped. The simplest way out, to allow every finite set, does not work: then a lowest set can fail to exist, already for six points below 8. Comparison under iteration, bounds on strength and a use in a proof are separate requirements.

## 6. Texts already entered

`ROADMAP.md` and `ROADMAP-DETAILS.md`: no false statement. "A definition of closed sets is fixed" should be "proposed, for all valid tapes, not for Mixed", and "all rows" needs "of the kind that tapes use". The Mixed page still says "not examined for charts". Old and new texts: `scratch/corr.py`.

## 7. Checks

`Aud.lean`: `differ`, `other_step`, `union_no`, `no_types`; only propext, Classical.choice, Quot.sound; no `sorry` (`Aud.log`). Not a library module. The author's build, axiom list and kernel replay were read as logs, not repeated. `steps.txt`: comparison of the diagrams for sets below 8. The paper by Qi was read for Definitions 2.6 to 2.9 only.
