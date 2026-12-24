# pages-cold: the Mixed page and the Track A page read cold

24 December 2026, Claude (Opus 5.6), subagent. Read as they stood after `pages-3` (d849729, Mixed also bad8db5), as a mathematician from outside would, sentence by sentence. I am a session of the same model as the authors and I know the project, so this is no outside reading. It is a first second reading of the passages that `pages-3` added.

**Wrong statements: none found.** Every example that I could compute comes out. Nine repairs of wording are in the pages.

## Not checked

* The third row of the chart of the stem: that a word sends 0 to 2, 1 to 4 and 2 to 256. With the tables up to 2¹² elements I only see that every word with the first two properties sends 2 to 12 or higher. The page rests on `stem_chart` here.
* The names in brackets were not compared with Lean again, except where a sentence stopped me (list below). That is the work of `pages-3` and the audits before it.
* The passages near rows 2, 8, 11, 12 and 13 to 23 of `BLOCKED-OPUS56.md` (least charts, recovery, the open question on critical names) I only read. No change there.

## Examples, computed independently

`scratch/rank.py` programs section 1 of the Mixed page from its words; `scratch/laver.py` makes the Laver tables; the terms come from the program of `../paper-read`, which was written from the paper proof. Logs beside them.

| Example | Result |
|---|---|
| stem: rank 1; two rows: rank 0 | agree |
| P = S (0,1,2,3,4,5)/3: tapes for m = 1, 2, 3 and ranks 2, 4, 8 | agree; m = 4, 5, 6 give 16, 32, 64, so the supremum ω is plausible (it is a theorem) |
| rule 2, both examples | ranks 0 and 1, last row dropped for the two reasons given |
| rule 5, S (2,3,4,5) | copy and completion as on the page |
| two copies and one completion from Qi's paper, a test of my program | agree |
| seed, `move s s () ()` (24 rows), word 0 (45 rows), word 01 (46 rows) | row by row the same; all valid |
| the six words | by hand with the rule of the page: x, x·2, x·ω, x·ω+x, x·ω², x·ω^ω; the exponents for 0, 01, 011, 012 also by program |
| Track A: F(0), …, F(3); j on 0, 1, 2; j·j on 0, 1; the omissions of 1, 2, 3 on mark 3; the supports of the marks 0 and 3; two omissions; reuse; (0;{1}) = mark 1 | agree |
| the sequence 2, 2, 6, 14 | coherent, each entry idempotent under composition |
| ω ≤₁ ω+1, not ω ≤₂ ω+1, a ≥ ω | by hand from the definitions on the page: agree. For ≤₂ the second condition fails with X empty and n = 1 |

## Sentences that stopped me, repaired

| Page, place | What stopped me | Now |
|---|---|---|
| Mixed 1, completing | "A, M, i, i+1 with l entries in A": I took M for one entry and programmed it so. It has l − 1 entries. The only example has l = 2, where both readings agree | said |
| Mixed 0 | C and H used without a place where they are explained | section numbers |
| Mixed 2, *raise* | "the Veblen function over F" not explained | one sentence |
| Mixed 4 | "word in j" and "left power" used without explanation | both said |
| Mixed 5, `Rcm` | "kid block", "link row" | pointed to the example of section 2 |
| Track A 2, total F | F is defined by critical points, which exist only if F is total; a circle for the reader | first the number of a word, from the tables; then F |
| Track A 2, family | "arrow"; "product of independent copies" | arrow: a map of names; each family says what the product is, the laws ask only for law 7 (as in `Family`, `Laws`) |
| Track A 3, critical names | F was both Laver's function and a set of places; mark n was not written as a term | the set is A; mark n is (n; {0, …, n}) (`anchor_at`, `enough`) |
| Track A 5, ≤₁ | "preserves": in one direction or in both? | related points go to related points (`FirstCondition`) |

## Still open for a reader, not repaired

1. Mixed 5: the *pieces* of a tape in the paragraph on `Rcm` are not explained. Without them the paragraph can only be believed.
2. Mixed 3: the ranked β-calculus is only named; a reader learns that there is a use, not which.
3. Mixed 1, rule 4: that the rank of the copies is found again with the same rules is clear only after the example. The example comes at once, so I left it.
4. Track A 5: many technical points in a row after the four actions. The table on pairs in ≤₂ is the best part and comes late.

## What could be cut (proposals)

1. Mixed 3, "Recognition" and "Comparison": the four bounds on numbers of steps could go to one table at the end; the text would keep "in polynomial time, counted in steps explained there".
2. Mixed 5, "Covering, seen in the rows": the last two paragraphs (`Rcm`, tapes that are not canonical) and the table "Who has read what" could go to `lanes/main/weak-base/EXPOSITION.md` or to an appendix. They are for readers of the proof, not of the page.
3. Track A 5, third action: the two sentences on the program that finds a diagram. "A law in place of law 5" and "Over all linear orders" could be an appendix, with one sentence left: there is such a law, it holds in all cases considered, and it does not single out patterns.
4. Both pages: the paragraph on readers and print files at the top. A reader from outside needs two of its sentences (what brackets mean; no outside reader), the rest could stand at the end.
