# integrate-evening: results of Codex, Dot and Gemini, evening of 25 December

25 December 2026, Claude (Opus 5.6). State of the files: 22:00 CST. What was changed later was not looked at. The end statements were compared with the notes and with the questions; the proofs were not read, Lean checks them. One reading.

**Part 1 (this version): WITNESSES (F). Part 2 (CROSS-ROOT, RECOVER, rows 11/30, 33, 35, 36, 37, Dot's results) follows.**

## 1. WITNESSES (F): the answer is no, if F is total

**The theorem** (Codex, `CodexForwardCounter`, namespace `LogicUnity.CrossRepo.RealizeCompletion.Raised`):

`not_universal (H : Leveled) : ¬ DyadicTests.Universal H`

`Universal H` (`RealizeCompletionJointMinimum`) says: for every tape P, every row k with `Step P k` and every minimal chart xs of P, the chart `forward H P k xs` is minimal for `target P k`. This is the question of OPEN-TARGETS, section 2, word for word. The only hypothesis is `Leveled` (Laver's F is total). It follows from I3 and is not proved here, so the refutation is conditional on it. Without total F, `Universal` cannot even be stated.

**What is missing**

* No counterexample with numbers. q must be "large enough", and the height n is defined as a minimum; neither has a practical bound. Whether d = 16, n = 64 fails is not decided.
* All failures lie in the raised family. Other tapes, among them `middle`, are not decided.
* The repair (greatest number instead of smallest) is proved for the raised family only.

**The rest of the lane**

| Statement | Theorem |
|---|---|
| for every power of two d ≥ 16 and every large enough power of two q: two consecutive heights n, n+1 fail, already with the single request d−1 | `failures` |
| for d ≥ 2^(k+4), in the same way: 2(k+1) consecutive heights fail on each single request d−4, …, d−1; all heights before pass | `streak` |
| wherever the solver fails in the family, the input is least, and the target has a least chart that projects to it and is strictly below the solver's | `Range.strict_failure` |
| the greatest number that solves the row always gives a least target chart in the family | `Range.greatest_least` |
| (F) holds for d = 4, n < 2^2059, and for d = 8, n < 8 + 2^2059, for all q | `four_every`, `eight_every` |
| d ≥ 8, 2d ≤ n ≤ 8d: failure exactly if a certain triple exists | `Range.window_iff` |

The two positive rows contain what Gemini and Dot had for d = 4 and d = 8 (N:integrate-gemini-7, N:integrate-gemini-9, N:integrate-dot-1, N:integrate-dot-2).

**Codex's note against Lean.** The statements above are as in `../../codex-2026-12-25/forward/NOTE.md`. Its explanation of the proof (offsets, price reduction, numerical order) was not checked step by step.

**Four of our theorems now say nothing.** They assume `Universal H`, which is false:

| Theorem | What still holds without it | Its conclusion |
|---|---|---|
| `DyadicTests.joint_of_universal` | `comparisons` | not decided |
| `DyadicTests.simultaneous_of_universal` | – | not decided |
| `DyadicTests.inclusive_of_both` (its second hypothesis, (R), is false too: `reverse_false`) | `inclusive_iff` | not decided |
| `Raised.Range.required` | `Range.one_test`, `Range.criterion` | **false for some parameters** (`failures` with `one_test`) |

Docstrings that say this were added to the four theorems and to `Universal`, comments only, in `RealizeCompletion{JointMinimum, JointEndpoint, JointTest, RaisedCriterion}`. These are older modules by Codex, under no running claim. All four files compile; the next full build will compile them and what imports them again.

Theorems that end in `¬ Universal H` under further hypotheses (`failure_from`, `obstruction`, and those of `GeminiWitnessForwardWindow`) are contained in `not_universal`. `verdict_global` is an equivalence and stays as it is.

**What is left of the target.** For a given minimal chart a program with a search finds one corrected list of words that serves every order of completion (`boundedList`, A-R2392). Open: a rule fixed in advance, such as "the greatest number", for all tapes; and `Simultaneous`.

## 2. Filed

* `CodexForward*` (36 modules) and the folder `../../codex-2026-12-25/forward/`, unchanged. The claim `2026-12-25-2011-codex-forward-selection` is DONE and released; no file was changed after 21:47. Neither Codex's notes nor the `AGENTS.md` of the vault give a rule of their own for commits, so the files were added by name with our `tools/commit.sh`.
* Codex's files of running claims are not committed and not changed.

## 3. Checks

* All 36 modules were compiled from source outside the shared build folder, so that Codex's compiled files were not touched (`scratch/build.txt`; it also lists the modules of part 2). They were not yet built with `lake`; the next full build does that.
* No `sorry`, no `native_decide`, no axiom of their own; every printed theorem uses at most propext, Classical.choice, Quot.sound (`scratch/axioms.txt`).
* Name clashes: none, 1,413 names in the 116 finished Codex modules against the library (`scratch/clash.log`). Checksums: `scratch/sha-codex.txt`.
* In no root file.
* `texts.py`, key `witnesses`: OPEN-TARGETS (table and section 2), blocked rows 8 and 27, ROADMAP, ROADMAP-DETAILS, WITNESSES.md, PROVISIONAL-GEMINI, MODULES.md. Log paragraph: `LOGTEXT1`.
