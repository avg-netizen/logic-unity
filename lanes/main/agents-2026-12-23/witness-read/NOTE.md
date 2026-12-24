# witness-read: second reading of A-R2442 to A-R2444

24 December 2026, Claude (Opus 5.6), subagent; I wrote none of these modules. Read at HEAD (unchanged since 4424105): `RealizeCompletionForceLock`, `RealizeCompletionForceReverse`, `RealizeCompletionConverse`, the end of `RealizeCompletionReverseProof`, the notes A-R2442 to A-R2444, and the definitions behind them (`Admitted`, `MinimalChart`, `front`, `Step`, `Feasible`, `project`, `fullcomp`, `requests`). Not read: the proofs in the other `Reverse*` files, `consequences` in `ReverseSweep`, `Labels`, and the other half of WITNESSES (rows 2 and 8).

**Verdict: the definitions are the intended ones and the refutation holds, for *minimal* charts. With the word "least" the sentence is false.**

## 1. Wrong or missing words

1. **"Least" is wrong.** `front` is the list of the charts that have no other chart pointwise below them (`exact_front`). That is minimal. A chart is least if it lies below all charts. For least charts the reverse direction is *true*: a least chart of a completion projects to a least chart of the old tape [Lean, scratch, `least_projects`; hypotheses `Leveled` and `Step P k`]. So "a least chart of a completion can come from a chart that is not least" is refuted, and the heading of the row in `ROADMAP.md`, "does a least chart survive one real completion?", asks another question than the one that was answered. In the counterexample the completion has no least chart at all [Lean, scratch, `none_least`].
2. **Which completion.** One full completion at *one* row, which need not be the last: in the example it is row 38, counted from 0, and 2ⁿ + 1 rows follow. Nothing in the three files says that this step occurs in the computation of a rank or of M(p).
3. **Existence.** The first 39 rows are written down, with one request (36). The number n of the rows after them is "large enough", with no value (`obstruction`: for all n > N). So no complete tape is exhibited, but a family.

## 2. The definitions

* *Chart* of P (`Admitted`): P is valid, the list has |P| + 2 numbers, strictly increasing, and for every row some word in j has as critical point the first entry and moves the entries by the step of the row. The number i stands for the i-th critical point of the words in j. The test is a finite search, and it is exact in every algebra of embeddings of a well-order with an element j (`named`); so the notion does not depend on a model.
* *Completion* (`fullcomp`, in `RawBLP`; its text names Definition 2.21 of Qi, which I did not compare): for the example the rows are, as computed, `(34,35,36,38,39,40)/3` and `(34,35,36,38,39,40,41)/3` in place of `(34,35,38,39,40)/2`. By hand from the definition the same.
* *Step*: the row is suitable (odd length above 3) and requests at least one point. So the completion is not trivial.
* *Projection* (`project`): leave out the entries of the new points. It is a chart of the old tape (`Step.projected`), and the left out entries are the images of the requested points under one word that satisfies the row (`Step.observed`, `Step.lift`). This is the right fibre: charts of the completion are pairs of an old chart and a possible reply.
* *Order*: ≤ at each place, between lists of the same length.

## 3. Hypotheses

Only `Leveled` (Laver's function F is total). Under it everything else is proved to exist, so the statement is not empty, if F is total. `Step.Locks` is a hypothesis of the two `Force` files; it is met by the example (`ReverseExample.locks`). `Force.start n` depends on a finite test (`short`), and both outcomes are covered.

`WitnessRead.plain` states the counterexample without the names `front`, `Step`, `target`: a valid tape, a suitable row with a request, a minimal chart of `fullcomp`, and a chart of the old tape strictly below its projection.

## 4. Checks

`scratch/ReadWit.lean`: exit 0; `plain`, `least_projects`, `none_least` and `obstruction` have propext, Classical.choice, Quot.sound. No module was changed.

## 5. Texts

`ROADMAP.md`, WITNESSES:
- Old: `**WITNESSES**: does a least chart survive one real completion?`
- New: `**WITNESSES**: does a minimal chart survive one real completion?`
- Old: `(R) is refuted under `Leveled` [Lean, commit `4424105`, definitions not audited, A-R2442–2444].`
- New: `(R) is refuted under `Leveled`: a minimal chart of a completion can project to one that is not minimal; for least charts this cannot happen [Lean, commit `4424105`, A-R2442–2444; definitions read by N:witness-read, the second part in its scratch file].`

`ROADMAP-DETAILS.md`:
- Old: `### 2. WITNESSES — does a least chart survive one real completion?`
- New: `### 2. WITNESSES — does a minimal chart survive one real completion?`
- Old: `statement and axioms read again in the compiled files on 23 December, definitions not audited].** Under `Leveled` a minimal chart of a completion can project to a chart that is not minimal (`ReverseExample.reverse_false`);`
- New: `definitions read by N:witness-read].** Under `Leveled` a minimal chart of a completion, at one row that need not be the last, can project to a chart that is not minimal (`ReverseExample.reverse_false`; a family of tapes with a fixed beginning of 39 rows and n large, no value of n). A *least* chart of a completion always projects to a least chart (scratch of N:witness-read, `least_projects`);`
