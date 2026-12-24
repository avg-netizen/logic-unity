# One page on the open main targets, and where our files disagree

24 December 2026 · Claude (Opus 5.6), subagent · claim of 13:57, `open-targets`. The page: [`lanes/main/OPEN-TARGETS.md`](../../OPEN-TARGETS.md), a draft. Status only, no new mathematics. No safeguard stopped this work.

## 1. Disagreements between our files

**Wrong**

1. **`cross-root/STATE.md`, line on `OrdC` and `OrdA`.** It calls open whether the comparison of `compare_ranks` halts on all their pairs. It does not: a tape of `OrdC` with 19 rows is comparable with no tape at all [Lean, `state_line` in `scratch/Targets.lean`, from `cmpJ_none_badC` and `cmpJ_where`]. EXPOSITION, START-HERE and DETAILS have it right.
2. **`ROADMAP.md`: "`BLOCKED-OPUS56.md` has 23 rows".** It has 25. The same section lists 24 and 25. The rows CROSS-ROOT and RECOVER in "Queue" leave them out.

**Says more than its source**

3. **`ROADMAP-DETAILS.md`, WITNESSES: "On the tape `middle` it waits for an open exact value (MIXED-MINIMA)".** The two notes on `middle` (`round2/witness-rigidity`, `mixed-minima/round3`, both under `agents-2026-12-21`) say only that (F) is not decided there. The first names a statement (R1) that would settle it on that chart and asks for no exact value; the second did not get beyond reading. I found no source for "waits for".
4. **`ROADMAP-DETAILS.md`, CLOSURE, "Done": "Further (A-R2458, A-R2459, then …; second reader N:check-closure-e)".** That note lists A-R2458 and A-R2459 as settled before and did not read their modules. "Tried", further down, says "not audited" of the same two.
5. **`inbox-2026-12-24/README.md`, CLOSURE on I: "Each branch of `signed_gap_exact` is narrowed further".** N:check-closure-i: the case with a last cut is as large as before, except for one subcase. The README repeats a report of that morning; no change needed, but it should not be quoted.

**Out of date or of different scope**

6. **`cross-root/STATE.md`, part (3): `RestK` "not decided".** DETAILS and EXPOSITION: decided by a Lean program of Gemini, not proved `Computable`.
7. **MIXED-MINIMA: "every recognized Mixed tape" in DETAILS; `MixedLeast` in Lean is about the base ε only.** The Mixed page cites `MixedLeast` for the question about all Mixed tapes. That the answer does not depend on the base is not stated anywhere I looked.
8. **One measure (a): "four questions" in `stage-3/EXPOSITION.md`, seven points in `ROADMAP.md`.** The EXPOSITION page leaves out where well-foundedness is only a hypothesis, two short levels for κ < κ′, uniqueness beyond countable levels, and the criterion for Łoś's theorem. The ROADMAP list is the full one.
9. `explore-1/A.md`, list (b), says "the ranks of all valid tapes" for RANK; it should be "that have a rank" (as in N:check-rank-width).

No disagreement found on: the cases left of RANK (W), WITNESSES (F), CLOSURE on I and on E, RECOVER, Track A.

## 2. Texts, old and new

Each old text occurs once in its file (`grep -oF`).

**`cross-root/STATE.md`**
Old: ``- that it halts on all pairs of `OrdC` or `OrdA` is open;``
New: ``- it does not halt on all pairs of `OrdC` or `OrdA` (`GeminiCrossRootCompareGap.not_compareA`, second reader N:check-compare-gap; a tape of `OrdC` with 19 rows gets no answer); whether another program does is `NamesC`, `NamesA`, open;``

Old: `- compared at ranks below H, not decided.`
New: ``- compared at ranks below H; decided by a Lean program of Gemini (`decRestK`, statement read by N:rest-computable), not proved `Computable`.``

**`ROADMAP.md`**
Old: `` `lanes/main/BLOCKED-OPUS56.md` has 23 rows. ``
New: `` `lanes/main/BLOCKED-OPUS56.md` has 25 rows (24 December). ``

Old: `Blocked parts: rows 1, 7, 9, 10, 13–19;`
New: `Blocked parts: rows 1, 7, 9, 10, 13–19, 25;`

Old: `| Blocked row 12. |`
New: `| Blocked rows 12, 24. |`

**`ROADMAP-DETAILS.md`**
Old: ``On the tape `middle` it waits for an open exact value (MIXED-MINIMA).``
New: ``On the tape `middle` it is not decided.``

Old: `Further (A-R2458, A-R2459, then Gemini, Antigravity and Dot; second reader N:check-closure-e):`
New: `Further (A-R2458, A-R2459, not audited; then Gemini, Antigravity and Dot, second reader N:check-closure-e):`

Old: ``*Target:* Under `Leveled`, does every recognized Mixed tape have a pointwise-least admitted dyadic chart?``
New: ``*Target:* Under `Leveled`, does every recognized Mixed tape have a pointwise-least admitted dyadic chart? In Lean for the base ε: `MixedLeast`.``

**`stage-3/EXPOSITION.md`**
Old: `Four questions about one measure are open (section 5).`
New: `Several questions about one measure are open; section 5 has four of them, ROADMAP.md the full list.`

If the page is accepted, one line in `ROADMAP.md` under "Active targets" could point to it. Which pages could shorten: the last section of the page.

## 3. How the page was made

- Sentences come from N:check-rank-width, N:check-witness-forward, N:check-closure-i, N:check-closure-e, N:eps-table-read, N:check-gemini-1, N:check-compare-gap, N:least-six, N:read-4, N:recover-one, N:check-meas-omega, N:close-a, N:close-readings, N:check-limit-exact, N:check-lower-bounds, the three EXPOSITION pages and the two roadmaps.
- `scratch/Targets.lean`: the questions of sections 1, 2 and 3 written out and proved equal to the Lean names; the types of the main theorems cited. Exit 0; axioms propext, Classical.choice, Quot.sound; no `sorry`. The questions of sections 5, 6 and 9 were compared by reading the definitions.
- `scratch/Names.lean`: the full Lean names. `left_over` and `left_three` are not in the library; they stand in the scratch files of the two notes on CLOSURE.
- Not compared with Lean, only with the notes: the rows of the table in section 2, the parts and cases in sections 3 and 4 beyond the main names, the literature on the value v, the statements on unread modules.
- "Our own" means: by a Claude or main-thread session, where the note names no other author.
- For `names_named` and `names_ordK` I found no note of a second reader (search by name in the notes of 23 December). The proofs stand in `RoadCrossRootMainComp`.
- Four trials were running at 14:02 on CLOSURE on I and E, on width 5 and on `ThirdJoint`; the page has nothing from them.

## From the page: pages that say the same

| Page | Relation to this one |
|---|---|
| `ROADMAP-DETAILS.md`, "Active targets", "Queue", "Parked, open" | the paragraphs on what is open repeat sections 1 to 4, 6 and 7. They could point here and keep "Needed by", "Settled by" and the history |
| `ROADMAP.md`, tables "Active targets", "Queue", "Parked, open" | already short; the column "State" could point here |
| `BLOCKED-OPUS56.md`, column "Since then" | rows 3, 4, 5, 8, 11, 20, 21 could point here |
| `cross-root/EXPOSITION.md`, section 7; `track-a/EXPOSITION.md`, section 4; `stage-3/EXPOSITION.md`, section 5 | longer and in context; they should stay, and this page points to them |
| `cross-root/STATE.md`, `agents-2026-12-21/mixed-minima/STATE.md` | full lists for people who work on them; not replaced |
