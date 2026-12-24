# audit-combined-31: second reading of `mixed-iteration`

24 December 2026, Claude (Opus 5.6), a session of the same model as the author. Read: `RoadMixedItc.lean` (commit 75c8a3b), its note, and the passages in the Mixed page (section 7), `ROADMAP.md` and `ROADMAP-DETAILS.md`. Rows 11 and 12 were not touched.

## 1. First: what is wrong or missing

No error in Lean. Three gaps in the texts:

1. **A condition was missing (Mixed page, DETAILS).** "Copies remain copies [`copy_keep`]" holds only if the moved points are again critical names of j. This is a hypothesis of `copy_keep`; under total F it always holds (`copy_keep_F`). The author's note has it. Corrected on the page; text for DETAILS below.
2. **The page did not say that a j is needed.** Every theorem begins with an action, and it is not known without total F or a large cardinal that one exists. On ℕ this is exact: an action exists if and only if F is total (`RealizeAbstractTables.omega_iff`). The note's remark "not known to me" can be replaced by this for ℕ; for other well-orders I know nothing more. Corrected on the page.
3. **`stem_change` and `base_change` state less than their comments.** `Changes` says that *some* tuple changes. The numbers 0,1,2,4,5 and 0,1,2,4,256 are only in the proof. They are right: `stem_numbers` in my check file states and proves them. For `base` the numbers follow in the same way; I checked them only with tables.

`ROADMAP.md` says "for Mixed … it fails for the stem". The stem is not a Mixed tape (`stem_not_mixed`), so a reader may take from this more than is shown. Text below.

## 2. The three questions

**Is `Copy` the notion of chart on the Mixed page, read among critical names? Yes.** Page: words in j with application only. `Copy`: also composition. Both give the same copies (`copy_words`). The conditions are the page's: valid tape with n rows, n + 2 increasing points, each row true for some embedding, not one for all rows. `pt` counts modulo n + 2, but entries of a valid tape never exceed n + 1.

**Are the hypotheses satisfiable, and is it said which are large cardinals?**

| Hypothesis | Satisfiable | Said? |
|---|---|---|
| an action with Laver's laws (all theorems) | if F is total, or if a mover exists | in the note; on the page only now |
| `Leveled`, total F (`copy_keep_F`, `mixed_copy`) | follows from a mover [`levelled`]; a proof without large cardinals is not known (Mixed page) | yes |
| two movers (`rank_same`) | large cardinal | yes, also in the docstring |
| a minimal chart with a gap at the end (`change_of_gap`) | yes: `base` (author's example) | yes |

For movers `mixed_copy` needs no separate hypothesis on F (`mixed_rank`).

**Do the texts say that nothing is shown for a Mixed tape in the negative half?** Page: yes. DETAILS: indirectly ("shown for `base` and the stem"). `ROADMAP.md`: no.

## 3. The other definitions

- `Iteration`, `Iteration.to`: stage n + 1 is map n applied to stage n; `to m d` composes the maps m, …, m + d − 1 in the right order. `iterate` is the usual iteration j, j·j, (j·j)·(j·j), …; the map from stage n is the generator of stage n. Finite stages only, as the note says.
- `Changes`: the same j and its embeddings before and after. Its last clause (no copy for k·j) follows from the first one by `copy_app`; it adds nothing, and does no harm.
- `move` is the isomorphism of the names by their numbers; it is the only one, since the names have type ω.
- I agree with the note, section 5: the positive half holds because copies depend on numbers only, and compares nothing.

## 4. Checks

- `scratch/AudItc.lean`: exit 0; ten theorems of the module and six of mine with at most propext, Classical.choice, Quot.sound.
- `scratch/tables.py`, own code for Laver tables with 2⁶, 2⁸, 2¹¹ elements: as last number after 0,1,2 for `base` every number from 4 on in the table occurs, 3 does not; for the stem after 0,1,2,4 none from 5 to 10. This agrees with the theorems. The number 256 rests on Lean alone (`RoadStem256.stem_least`).
- Not repeated: the official build and the kernel replay.

## 5. Texts

`lanes/main/mixed/EXPOSITION.md`: corrected and reader entered (this commit).

`ROADMAP.md`. Old: "with the embeddings of the first stage as witnesses it fails for the stem (N:mixed-iteration, no second reader);" New: "with the embeddings of the first stage as witnesses it fails for the stem, which is the beginning of every Mixed tape but not one itself; for Mixed tapes this half is open (N:mixed-iteration, second reader N:audit-combined-31);"

`ROADMAP-DETAILS.md`. Old: "with the embeddings of the first stage as witnesses copies are kept, but new ones appear, shown for `base` and the stem: `base_change`, `stem_change`) [Lean, `RoadMixedItc`, no second reader; N:mixed-iteration]" New: "with the embeddings of the first stage as witnesses a copy is kept if its points are moved to names, but new ones appear, shown for `base` and the stem, not for a Mixed tape: `copy_keep`, `base_change`, `stem_change`) [Lean, `RoadMixedItc`, second reader N:audit-combined-31; N:mixed-iteration]"
