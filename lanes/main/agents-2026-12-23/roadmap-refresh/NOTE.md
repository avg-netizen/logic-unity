# ROADMAP.md and ROADMAP-DETAILS.md: brought up to date

24 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-roadmap-refresh`. No research; rows 24 to 32 only as the pages have them.

## Missing

* The two pages are not changed yet: `texts.py` checks the texts, `texts.py --apply` writes them (for the main thread).
* `ROADMAP-DETAILS.md` was read in its head, stages 2a to 2c and 4 to 5, Track A, RANK, WITNESSES, CROSS-ROOT, RECOVER, ONE MEASURE, CLOSURE, MIXED-MINIMA, FINITE PROOF, the later targets and Pruned. Long cells were cut in my view, so I did not see all of them to the end. The section "3. One measure" with its small headings was not read, only searched for sums with moving maps.
* The Lean names in the new texts come from the pages. Statements were read for the main ones only (N:day-summary).

## What changes

* **`ROADMAP.md`:** date; blocked rows 24 to 32 in all places; new rows for RANK, CROSS-ROOT, RECOVER, ONE MEASURE (b), CLOSURE, MIXED-MINIMA, FINITE PROOF; the paragraph "Free targets" is a table with one line each; what is closed for our agents after the stops, and that it is open for everybody else.
* **`ROADMAP-DETAILS.md`:** wrong dates and two wrong pointers to the user's decisions, which stand in `ROADMAP.md`; overtaken sentences on names, walls, width 5 and Track A; three generations of the theorem on base steps are one paragraph. Their names stay in `weak-base/EXPOSITION.md`.
* **Not touched:** the decisions of the user, the rule on changing course, the open questions, "Pruned" (compared by `diff`, no difference).

A replaced line is guarded by a hash: if somebody changes it before `--apply`, the check says BAD and nothing is written.
