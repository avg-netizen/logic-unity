# integrate-evening: results of Codex, Dot and Gemini, evening of 25 December

25 December 2026, Claude (Opus 5.6). State of the files: 22:00 CST. What was changed later was not looked at. The end statements were compared with the notes and with the questions; the proofs were not read, Lean checks them. One reading.

| Target | State | Section |
|---|---|---|
| WITNESSES (F) | **settled: no**, under total F | 1 |
| CROSS-ROOT, names for the classes `OrdC` to `OrdG` | **settled: yes**; the main question stays open | 2 |
| RECOVER, two points | **settled for two words**; open for three or more | 3 |
| MIXED-MINIMA (rows 11, 30) | open, in a sharper form | 4 |
| Patterns of order 3 (row 35) | rules with the sixth rule: **incomplete**; comparison open | 5 |
| H_N (row 33) | open, Codex is working on it | 5 |
| Copies above a roof (row 36), crossings of order 4 (row 37) | open, partial results | 6 |
| Dot: certificates by width, D₂, closure on E | no rank, no certificate; two attempts given up | 7 |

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

## 2. CROSS-ROOT: names for all classes up to `OrdG`

By Codex, 42 modules `CodexCrossRoot*`, folder `../../codex-2026-12-25/crossroot/`. No theorem named here has a hypothesis.

**Missing first.** `MainQuestion` is open: a program that finds a name for every valid tape with a rank below H. It is left exactly for the tapes that are prime and in none of `WordClass`, `SplitTape`, `WordTape` (`WeakWords.main_iff_remaining`); it is enough to find for each of them a tape of `WordClass` with the same rank (`main_iff_stand_in`). No bound on the running time is given.

| Statement | Theorem |
|---|---|
| one computable table of blocks, with the ε-jump, for all epsilon numbers below H | `fullTable_spec` |
| names for `OrdC`, `OrdA`, `OrdB`, `OrdJ`, `OrdE`, `OrdG` | `namesC`, `namesA`, `namesB`, `namesJ`, `namesE`, `namesG` |
| a program compares the ranks of any two tapes of one class, below H | `comparesC` to `comparesG` |
| the older open statements on starting tapes and on steps between epsilon numbers | `jumpTab`, `startTab`, `jumpP`, `epsP` |
| the formula for x[n] at the fixed points | `succAll`, `basesBelow`, `fixedBelow`, `fixedAll` |
| names for the larger class `WordClass` | `WeakWords.names_words` |

This answers blocked rows 13, 17 and 25. The comparisons `covA` and `covE` read from the terms still do not decide all pairs; the new program goes by names.

## 3. RECOVER: two words on two points

By Codex, 22 modules `CodexRecover*`, folder `../../codex-2026-12-25/recover/`; tables by Gemini.

**Missing first.** Three or more arbitrary words on two points (row 24), three or more points in general, and the tables for n ≥ 7 as a whole (row 12).

* **Any two words**, made by application and composition, show the same signed patterns on two points for any two movers at any two limit ranks (`CodexRecoverTwo.two_words`). The movers are the only data; there is no further condition.
* The same for every set of words of the forms aᵏ and aᵏ∘b (`CodexRecoverBoth.signed_chains`), and for some larger families (`CodexRecoverTower.signed`).
* For all words on two points: it is enough to test one class of equal words and one word outside it, for arbitrarily large n (`two_iff_tests_from`). If two movers differ, there is a least point x where they do, and t·x = x for some t with 0 < t < x (`first_two`). By Gemini, such a point is an epsilon number (`GeminiRecoverFirstFailureReflection`).
* Tables by Gemini, now equal for all movers: n = 7 on [γ(3), γ(3)·γ(0)), n = 8 on [σ, γ(3)) and [μ₃, γ(4)), n = 9 on [μ, γ(2)). Left: [γ(3)·γ(0), μ₄) for 7, [γ(3), μ₃) for 8, [γ(2), γ(4)) for 9.

## 4. MIXED-MINIMA (rows 11, 30)

By Codex, 3 modules `CodexMinima*`, folder `../../codex-2026-12-25/minima/`.

Nothing is decided: neither one of the five places of the seed nor the whole question. Proved is the form of the question. `mixed_least_iff`: `MixedLeast` holds if and only if, under total F, all five tests on the seed hold and a certain drop never occurs in a later row (`NoMoveDrop`). `some_mixed_iff`: some legal Mixed tape has a least chart if and only if the five tests hold. So one failed test would settle everything with no. A triple (i, e, t) with 2 ≤ i < 256 < e has t at least a tower of height 2060 (`overshoot`), so a direct search does not reach such t.

## 5. Patterns of order 3 (rows 35, 33)

**Row 35, by Gemini:** `GeminiPatOrdLSRRefute`, no hypotheses, N = 3. B\* does not derive P\* by D, W, R, T, T⁺ and the new sixth rule (`BStar_not_derivesLSR_PStar`), although the values are equal. So these rules do not decide all pairs (`not_CN_LSR`). This is the step that was missing in N:integrate-gemini-12, section 1. Not covered: versions of the sixth rule with several points, N ≥ 4 (a later file by Gemini has that in its title; not looked at), and any other program that compares patterns.

**Row 33, by Codex, not in the repository** (claim running at 22:00). State of its note at 21:49: H₃ is neither proved nor refuted, and there is no bound for κ₃. H at a pattern Q is equivalent to one relation ≤₁ between two ordinals (`h_iff_cut`). H₃ holds at the four hard pairs of section 9 of N:pattern-order. For patterns with three points and a turn, a failure can only have one of two values (`three_failure`); for larger patterns no such list is known. These files compile; they are not filed.

## 6. Rows 36 and 37

* **Row 36, by Codex:** 13 modules `CodexFirstRoof*`, folder `../../codex-2026-12-25/first-roof/`. Two arbitrary points above β are copied (`copy_two`), three if the first two are β and β+1 (`copy_boundary`). For three points anywhere it is stated what a failure must look like (`three_obstruction`); whether one occurs is open. No rank follows.
* **Row 37, by Gemini:** `GeminiWallsFourArch`. A crossing with s = 2 for order 4 needs a pair i < y < j of a certain form over it (`crossing_row_four_arch`), so for sets of at most three points row four is exact (`row_four_exact_of_card_le_three`). `HardWallConverseN 4` is open.

## 7. Dot

* **Certificates by width** (`DotWidthFourDisplay*`, 5 modules): for n ≥ 4, all valid tapes of width at most n have certificates if and only if long charts for n exist (`cert_iff_long_plain`). So `CertConverse 4` is the same as `HasLong 4`, not an easier question, as our note N:zfc-weak-displays, section 5, supposed. Neither is shown to hold. The headers of two filed copies were changed to say so.
* **D₂** (`DotRankD2Virtual*`, 17 modules, given up): certificates for blocks after a further row; no rank for D₂.
* **Closure on E** (`DotEClosurePrincipalDesert*`, 2 modules, given up): the least ordinal with no wall at or above it is a power of ω and at most S_E; S_E = C_E stays open.

## 8. Filed

* `CodexForward*` (36 modules) and the folder `../../codex-2026-12-25/forward/`, unchanged. The claim `2026-12-25-2011-codex-forward-selection` is DONE and released; no file was changed after 21:47. Neither Codex's notes nor the `AGENTS.md` of the vault give a rule of their own for commits, so the files were added by name with our `tools/commit.sh`.
* In part 2: `CodexCrossRoot*` (42, without `CodexCrossRootIndexed*`), `CodexRecover*` (22), `CodexMinima*` (3), `CodexFirstRoof*` (13) with their folders; and 31 modules by Dot (24) and Gemini (7) from the inbox. In the copies of `DotWidthFourDisplayAllWidths`, `DotWidthFourDisplayUniversalTape`, `GeminiPatOrdLSRRefute` and in our copy of `GeminiPatOrdLSRIncomplete` only comments differ from the originals. Memos and claims: `memos/`.
* Codex's files of running claims are not committed and not changed: `CodexCofinal*`, `CodexGapH*`, `CodexWidth*`, `CodexSeed*`, `CodexSignedI*`, `CodexCrossRootIndexed*` and their folders.

**Left for the next round, because written or changed after 22:00** (not read):
* Codex: the running claims above.
* Dot: `DotMeasTwoMovers*` (row 21), `DotDirtyPortCopy`.
* Gemini: `GeminiPatOrdLSRAllN`, `GeminiPatOrdLSRParamRefute`, `GeminiWalls3ShiftedReduct`, `GeminiRecover{FullCnfReflection, FirstFailureParams, FirstFailureCollection, FirstFailureRegular, ThirdBandModFourComplete, IteratedDerivVeblen, LeftPowPeriodic, R5BandNine, R6BandNine, DyadicZeroBit, MuBandTen, BandThreeMulG3Seven, Mu4ToMu3Eight}`.

## 9. Checks

* All 116 modules by Codex were compiled from source outside the shared build folder, so that Codex's compiled files were not touched (`scratch/build.txt`). **They were not yet built with `lake`; the next full build has to do that**, also for `GeminiRecoverFirstFailureReflection`, which imports one of them. The other 30 modules from the inbox are built with `lake`, without errors.
* No `sorry`, no `native_decide`, no axiom of their own; every printed theorem uses at most propext, Classical.choice, Quot.sound (`scratch/axioms.txt`).
* Name clashes: none, 1,413 names in the 116 finished Codex modules against the library, and 299 names in the 31 modules from the inbox (`scratch/clash.log`). Checksums of the originals: `scratch/sha-codex.txt`, `scratch/sha-inbox.txt`.
* In no root file.
* `texts.py`, key `witnesses`: OPEN-TARGETS (table and section 2), blocked rows 8 and 27, ROADMAP, ROADMAP-DETAILS, WITNESSES.md, PROVISIONAL-GEMINI, MODULES.md. Keys for part 2: `crossroot`, `recover`, `mixed`, `patterns`, `zfc`, `dot`, `modules`. Log paragraphs: `LOGTEXT1`, `LOGTEXT2`.
