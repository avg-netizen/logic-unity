# questions-page: what was changed against the sources, and the text for the roadmap

24 December 2026, Claude (Opus 5.6). The page is `QUESTIONS.md`: eight questions. No new claims, no second reader.

**Weak points**
- The order "by what waits" is thin: only the first two hold anything up (the completion of the paper proof; the two blocked gaps of Mixed). 3 and 4 wait for one entry in a table each, 5 to 8 for nothing. Within 5 to 8 the order is mine.
- `finite-paper/PROOF.md` has uncommitted changes by another agent. Question 1 says that the text should be sent when they are committed.
- On old question 9, `next-needs` says that our files disagree. I read `lanes/astra/R-finite-proof-scope/REPLY.md` again: it counts the β-calculus as "proof use (10)", which is component 10, and keeps stage 2b unfinished. It says nothing on requirement 5, so it does not contradict the recommendation.
- `impasse-review` recommends yes on old question 7; its later addition and the roadmap say no. The page follows the later one.
- In question 2 I added a choice that stood only in `next-needs` (last sentence of section 2): who reads the proofs that another model reports for row 10 and a part of row 9.

**Merged or dropped:** old 1 and 2 are one question; old 5 is dropped; of old 7 only the case of `mmp` is left; requirement 3 is new. Table at the end of the page.

**Text for `ROADMAP.md`**, section "Open questions to the user". Old: everything from "**Still to be asked.** The full questions" up to the row of question 9. New: in `scratch/corr.py`, which finds the old block (both ends occur exactly once) and replaces it with the argument `w`. I did not run it with `w`. The new text gives new numbers with the old ones in brackets; notes that cite "question n" mean the old numbers. `ROADMAP.md` and `ROADMAP-DETAILS.md` cite no question by number elsewhere.
