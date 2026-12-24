# Eight questions for you

24 December 2026. Written by Claude (Opus 5.6), a subagent, from our notes; nothing new is claimed here. The questions are ordered by what waits for them.

**Short answer, if you agree with everything:** 1 yes, 2 the second gap, 3 no, 4 no, 5 no, 6 no, 7 yes, 8 no. You can reply "as recommended", or name only the numbers where you differ. No running work stands still because of any of them; 1 and 2 hold up something that we cannot do ourselves.

**Words used below**
- *Tape:* a finite table of numbers that describes how embeddings move finitely many points (Qi's notion). *Mixed* is the class of tapes that you made our first benchmark.
- *Level:* one kind of finite pattern together with the structures it describes. Mixed is one; the others here belong to the side line on one measure.
- *Finished:* a level counts as finished if it meets six requirements: (1) a finite calculus in which each pattern has a least copy among the things it describes, (2) a theorem saying which embeddings the patterns determine, (3) comparison under iteration: what a pattern says is carried along when an embedding is applied again and again, (4) bounds for its strength from above and below, (5) a use in an actual proof, (6) a justified notion of closed set, your decision 7. No level is finished.
- *Blocked:* a safeguard stopped our agents there. That says nothing about the mathematics, and another model may take the target.

## 1. Shall Astra read the paper proof about Mixed?

- **Asked.** We have a proof on paper that the standard forms of Mixed tapes have no infinite descending sequence, from a weak base theory and one case of Kruskal's theorem on finite trees; may we give it to Astra, the other model that has advised you, to check every step?
- **Yes:** the proof gets the independent reader that your decision 9 asks for, and counts as complete if no error is found.
- **No:** it stays usable, marked "by hand", until you name another reader.
- **We recommend yes:** a computer proof of the theorem exists too, but it does not show that the definitions are the intended ones, and all readers so far were sessions of one model.
- **Waiting:** the completion of this proof, and nothing else; the text is being revised at the moment, so it should be sent when that is committed.

## 2. Which blocked gap of Mixed goes to another model first?

- **Asked.** Two of the six requirements are blocked for us at Mixed: the first gap is least copies (requirement 1, row 11 of our list of blocked targets), the second is which embeddings the tapes determine (requirement 2, row 12).
- **If you name one,** that gap is tried again; **if you say "none",** Mixed stays unfinished, whatever we do on the other requirements.
- **We recommend the second gap,** because the first one also depends on exact values that are open in the literature.
- **Waiting:** every further step towards a finished Mixed on these two points.
- **A related choice:** another model reports a proof for row 10 and for a part of row 9 (names for all tapes up to a certain rank), which nobody on our side has checked; if you want to use it, please say who shall read it.

## 3. Is "comparison under iteration" met for Mixed?

- **Asked.** We now have a theorem that a tape has the same copies at every stage of an iteration, if one looks only at the special points that belong to the embedding (its critical points) and lets each stage use its own embeddings; does this meet requirement 3?
- **Yes:** Mixed has one requirement less to meet, and stays unfinished because of the others.
- **No:** the theorem is recorded as a partial result, and the requirement needs either other points, which is the second gap of question 2, or a wording that says which embeddings may be used at the later stage.
- **We recommend no:** the theorem holds because a copy among these points depends only on their numbering, so nothing is really compared; and if the embeddings of the first stage are kept, new copies can appear (shown for the three rows with which every Mixed tape begins, open for Mixed tapes themselves).
- **Waiting:** one entry in the table of requirements, no work.

## 4. Does the proof system on Mixed tapes count as "a use in a proof"?

- **Asked.** Mixed tapes can replace the ordinals in a known infinitary proof system (Carlson's propositional calculus with ranks), and the main theorem about that system then holds with tapes; does this meet requirement 5?
- **Yes:** Mixed has one requirement less to meet, and stays unfinished because of the others.
- **No:** it still counts for the general aim that the patterns should serve proof theory, but a proof that needs the tapes remains to be found.
- **We recommend no:** the system uses only the order of the tapes, and any other notation for the same order would do as well.
- **Waiting:** one entry in the table of requirements, no work.

## 5. Is the notion of closed set good enough for the level with one fixed function?

- **Asked.** One level of the side line describes points together with one fixed function, for example "add a fixed ordinal in front" or "multiply by ω"; decision 7 wants its notion of closed set to be justified independently and beforehand, but our reason was found afterwards and contains a choice.
- **Yes:** the level meets requirement 6, and would still lack bounds for its strength and a use in a proof.
- **No:** its theorems stay as they are, without that requirement.
- **We recommend no,** by the wording of your decision; a more natural notion was tried for "multiply by ω" and gave no calculus.
- **Waiting:** nothing.

## 6. Does a level count as "with moving maps" if its maps are only labels?

- **Asked.** In one level of the side line the patterns name maps, but we proved that these names add no condition on the copies; shall it count as a level with moving maps?
- **Yes:** we could report a level with moving maps that has the finite calculus and a theorem on closed sets, although its maps say nothing.
- **No:** the table says "labels only", and the level counts as the simpler one without maps.
- **We recommend no,** and we say it of this level directly; the general rule that we first proposed for decision 7 is withdrawn, because a level whose map is only a colour satisfies it.
- **Waiting:** nothing.

## 7. May the side line on one measure end?

- **Asked.** This line studies structures built from a single measure on a cardinal; may we stop looking for new levels there, and also stop comparing two such structures with each other?
- **Yes:** the results are kept with their limits, and the agents work on Mixed and the proof in question 1.
- **No:** the search goes on, although we know no step outside two blocked targets (rows 21 and 22) that would say more about the measure, and the comparison goes on with cases that nothing needs.
- **We recommend yes:** it is proved that the patterns we can build there see only the order of the steps and not the measure.
- **Waiting:** nothing; the roadmap already plans no further level of the kind that we can build.

## 8. Shall work on two measures start?

- **Asked.** A written plan exists for the next larger case, two measures on one cardinal; do we start it: not at all, with one trial theorem, or completely?
- **Trial:** one theorem that could show that our definitions are wrong, and then a new decision; **completely:** at least as much work as the comparison for one measure, which is about 35,000 lines of computer-checked proof.
- **Not at all:** the plan is kept, and nothing is lost.
- **We recommend not at all, for now:** it finishes no level and removes no known obstacle; the author of the plan recommended the trial, and that is reasonable if you want to enter this area for its own sake.
- **Waiting:** nothing.

## What was merged or dropped

| Question in the old table | Now |
|---|---|
| 1 (new levels on one measure) and 2 (comparison of two levels) | merged in question 7; both ask whether the side line ends |
| 3 (blocked row) | question 2 |
| 4 (Astra) | question 1 |
| 5 (a separate Lean project for the weak base theory) | **dropped, it has answered itself:** its purpose was the computer proof of the theorem in question 1, and that was reached without it |
| 6 (two measures) | question 8. The plan has two more questions, which two measures and what comes after the trial; they arise only if you start |
| 7 (a new condition in decision 7) | the condition is **dropped**, we no longer recommend it; what is left is question 6 |
| 8 (closed sets) | question 5 |
| 9 (proof system) | question 4 |
| not in the old table: requirement 3 | question 3 |

**Sources**, all in `lanes/main/agents-2026-12-23/`: `impasse-review/REVIEW.md`, section 5 (old questions 1 to 8); `two-measures-spec/SPEC.md`, section 6; `next-needs/NOTE.md` (question 4, table of requirements); `mixed-iteration/NOTE.md` and `audit-combined-31/NOTE.md` (question 3); `rep-complete/NOTE.md` (question 5); `content-test/NOTE.md` (question 6). Where a recommendation changed after a source was written, this page gives the later one.
