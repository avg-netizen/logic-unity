# impasse-review: errors in the roadmap, and suggested texts

24 December 2026, Claude (Opus 5.6), subagent. The report is `REVIEW.md`, its tables are `TABLES.md`. No Lean, no new research. Read: `ROADMAP.md`, `ROADMAP-DETAILS.md` (stages, targets, decisions; not the long sections on one measure), `I1-PROGRAMME.md` (the component table only at its ends), the blocked list, and the notes named there. Not read: inbox files of Gemini and Dot; files on blocked targets beyond what the roadmap and the list record. The four running lanes (`finite-models`, `named-models`, `formal-sentence`, `mul-movers`) are left open.

## 1. Where the roadmap is wrong, out of date or contradicts itself

1. **Decision 8 is about Candidate A, and the roadmap does not say what that is.** The term occurs only in "When to change course". By `I1-PROGRAMME.md` it means Qi's tapes and what is built on them, not stage 3. The impasse at one measure is therefore not the case the rule describes. For Candidate A the rule is not met: FINITE PROOF is neither settled nor parked, and is advancing. "Blocked" is neither of the two words of the rule.
2. **`blk` and decision 7.** The roadmap says that the wording of decision 7 calls `blk` finished. It does not: decision 7 says "only with", and keeps strength and use in a proof as separate requirements. `blk` meets requirement 6 and the five parts, no more. (My page `EXPOSITION.md`, section 4, says only that it passes the test with both conditions, which is right.)
3. **WITNESSES and CLOSURE "uncommitted".** A-R2440–2457 are committed since 23 December, 16:35 CST (`4424105`), A-R2458 and A-R2459 too (`f3712a3`). A-R2459 is not mentioned; by its own heading the question is still open.
4. **ONE MEASURE (b), "Chosen next step".** It contradicts the paragraph above the stages, by which no level on the points alone is planned; by `same_truth` a fixed list of sets adds no relation on the points. With other elements it is row 22.
5. **Two references to `stage-3/EXPOSITION.md`** point to old section numbers (3 and 9; now 4 and 5).
6. **"Still to be asked" is incomplete.** Missing: closing ONE MEASURE (a), and the closure of `rep S`, both called questions to the user elsewhere in the file. `mmp` is covered by the question on `Own` if the answer is yes. The question on `revmat` is less urgent, since `finite-models` builds the base without it.
7. **Stage 0** "lacks nothing" beside "No level is finished": both can stand if it is said that stage 0 is a control case.
8. **Mixed has a ranked β-calculus** (A-R2313; `beta_*` in N:stages). Details lists it, the short table does not, and nobody has tested it against requirement 5.
9. **CROSS-ROOT:** the blocked list records that another model reports row 10 and one part of row 9 as done. The roadmap does not say so. Not checked by us.
10. **`I1-PROGRAMME.md`**, component table: last changed on 22 December; nothing on one measure. It asks to be kept up to date.
11. **Two measures:** the recommendation (one trial theorem) does not follow from decision 8. It can only be justified as a wish to enter that regime.
12. To be changed when `named-models` reports, not now: the strength entries for `rep S`, graded [hand], for which results in Lean are already committed (`28fdb75`, `0ae7418`).

## 2. Suggested texts

Each old text occurs exactly once in its file (`scratch/corr.py`, run before the commit).

1. `ROADMAP.md`
   - Old: State of 23 December 2026, 23:30 CST. This file
   - New: State of 24 December 2026, 01:45 CST. This file
2. `ROADMAP.md`
   - Old: **No level is finished.** With the copies
   - New: **No level is finished** (stage 0 is a control case without moving maps and is not counted). With the copies
3. `ROADMAP.md`
   - Old: a translator that runs; structural WQO;
   - New: a translator that runs; a ranked β-calculus on the canonical tapes (A-R2313; not tested against requirement 5); structural WQO;
4. `ROADMAP.md`
   - Old: (`lanes/main/stage-3/EXPOSITION.md`, section 3)
   - New: (`lanes/main/stage-3/EXPOSITION.md`, sections 4 and 5)
5. `ROADMAP.md`
   - Old: [Lean, uncommitted, definitions not audited, A-R2442–2444]
   - New: [Lean, commit `4424105`, definitions not audited, A-R2442–2444]
6. `ROADMAP.md`
   - Old: Blocked parts: rows 1, 7, 9, 10, 13–19.
   - New: Blocked parts: rows 1, 7, 9, 10, 13–19; for row 10 and one part of row 9 another model reports a proof, not checked by us.
7. `ROADMAP.md`
   - Old: Chosen next step: ordinals with the points κ_i and a fixed list of sets, each with a computable rule for names. Rows 21, 22 are blocked.
   - New: No unblocked next step is known. The earlier choice, the points κ_i with a fixed list of sets, gives no relation on the points beyond order (`same_truth`, `param_iff`). Other elements of the iterates: blocked row 22; sums with moving maps: blocked row 21.
8. `ROADMAP.md`
   - Old: Candidate A keeps its priority while it advances the programme.
   - New: Candidate A (Qi's tapes and what is built on them, `I1-PROGRAMME.md`, section 2; not stage 3) keeps its priority while it advances the programme.
9. `ROADMAP.md`
   - Old: **Still to be asked:** whether work on two measures starts:
   - New: **Still to be asked** (as questions with one-word answers: `lanes/main/agents-2026-12-23/impasse-review/REVIEW.md`, section 5): whether ONE MEASURE (a) is closed; whether the search for new levels on one measure ends; which blocked row another model takes first; whether the closure of `rep S` meets decision 7; whether work on two measures starts:
10. `ROADMAP.md`
   - Old: so the wording of decision 7 calls it finished;
   - New: so it meets requirement 6; requirements 4 and 5 are separate, and nothing is claimed about them for `blk`;
11. `ROADMAP.md`
   - Old: (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`); whether Astra
   - New: (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`; less urgent since N:finite-models builds the base without it); whether Astra
12. `ROADMAP-DETAILS.md`
   - Old: Through A-R2439 the notes are committed; A-R2440–2458 (WITNESSES, CLOSURE on E) are uncommitted, not audited, and quoted as such.
   - New: Through A-R2459 the notes are committed; A-R2440–2459 (WITNESSES, CLOSURE on E; commits `4424105`, `f3712a3`) are not audited, and quoted as such.
13. `ROADMAP-DETAILS.md`
   - Old: [Lean, uncommitted work of the Codex main thread, A-R2442–2444;
   - New: [Lean, work of the Codex main thread, commit `4424105`, A-R2442–2444;
14. `ROADMAP-DETAILS.md`
   - Old: A-R2440–2457 uncommitted, not audited;
   - New: A-R2440–2457 committed in `4424105`, not audited;
15. `ROADMAP-DETAILS.md`
   - Old: Uncommitted, 23 December: A-R2458 and
   - New: Committed 23 December (`f3712a3`): A-R2458, A-R2459 and
16. `ROADMAP-DETAILS.md`
   - Old: Chosen next step, not forced by these theorems: ordinals
   - New: Earlier choice of a next step, not forced by these theorems, and without effect on the points alone (`same_truth`, `param_iff`): ordinals
17. `ROADMAP-DETAILS.md`
   - Old: `lanes/main/stage-3/EXPOSITION.md`, section 9
   - New: `lanes/main/stage-3/EXPOSITION.md`, sections 4 and 5
18. `I1-PROGRAMME.md`
   - Old: no formalism built here yet.
   - New: no formalism built here yet. For one normal measure (23–24 December): calculi on the points of its iterates; they do not see the measure (`ROADMAP.md`, stage 3).

## 3. What to check in the review

- Judgements, not facts: the kind of obstruction in Table 1, the recommendations, and "nobody has an idea" for the upper bound (this is what the roadmap records).
- That most work since midday on 23 December was on one measure is read off the names of our claim files, not counted.
- Which blocked row to give away first (12) is my choice: it is a gap of the benchmark and, unlike row 11, is not recorded as waiting for an open number.
