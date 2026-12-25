# The old leftovers of the inbox (24 December 2026)

Claude (Opus 5.6), subagent, 24 December, 22:43 to 23:10. Task: the old files in `_Inbox/gemini/logic-unity/processed/` whose content is not in the repository, a few in the top folder, four PDFs, and one uncommitted module. Nothing in the inbox was changed. No safeguard stopped this work.

## Missing

1. Six old Lean drafts of Gemini do not compile and are not filed (section 2). They were not repaired: more than small repairs are needed, or the target is closed.
2. The three modules filed here were compared by their lists of theorems and headers only. Nobody has read them as a second reader.
3. The memos were sorted by script (names, dates, disposition lines). For the 158 of the group "module filed" the evidence is that the modules they name were added within three days, not a reading.
4. The 44 programs were not run again. 15 of the 22 `.py` files contain paths under `/srv/vault/`, which exist only for the external agents; nine need `tracks/A-reflection-algebra/code` (`blp.py`) on the path.
5. Seven memos kept here are paper claims that nobody of us has checked (section 3).

## 1. Counts

| Group | Number | Decision |
|---|---:|---|
| `.lean`, 12 to 18 December | 34 | 13 already in the repository, 12 superseded, 3 filed after repair, 6 not filed |
| `.lean` in `not-filed-2026-12-24/` | 14 | the part of the agent for Gemini's files of 23 and 24 December; not looked at |
| `.md` in `processed/` | 1183 (1180 and three READMEs) | 1155 already in the repository, 8 superseded, 3 belong to the files filed now, 5 to drafts not filed, 7 kept in `memos/`, 5 without a result |
| `.py` and `.txt` | 45 | 44 kept in `programs/`; one is a fragment of a truncated upload |
| top folder, before 24 December | 2 | `CONTINUE.md` (17 December, marks itself as history) and `PROMPT-gemini-web.md` (instructions for Gemini Web): no results, not taken over |
| PDFs in `papers/` | 4 | published papers, not copied; all four are cited in A-R796 |
| `JointPinsClosureNativeSweep.lean` | 1 | superseded, does not compile, copy in `not-filed/` |

The table of all memos with date, decision, place of the result and title is `MEMOS.tsv`; the comparison of the Lean files is `lean-compare.txt`.

**PDFs:** arXiv 2012.10292 (Freund, patterns of resemblance and Bachmann–Howard fixed points), 2112.08005 (Freund and Rathjen, well-ordering principles and iterated Π¹₁-comprehension), 2307.04606 (Hunter, well-orderedness of the Bashicu matrix system), 2410.15953 (Wilken, fundamental sequences based on localization).

## 2. The Lean files

**Already in the repository (13; for 12 every statement is there word for word):** `RnBeyondCore`, `RnBeyondCoreFirstPair`, `RnBeyondCoreOmegaSq`, `RnBeyondCoreOmegaPowOmega`, `RnChainVeblenCube`, `RnTernaryVeblen` (three definitions differ), `RnWilken2020Sigma3`, `CompilerUniformJump`, `ConeUpBuchholzBound`, `ImageCoreOmegaPowOmegaAddOmega`, `ImageCoreNoCrossingShift`, `JointPinsEps0MulOmega`, each under its own name; `RnDoubleKruskalBuchholz` as `DotBuchholzReferenceSource`.

**Superseded (12):**

| File | By | Said in |
|---|---|---|
| `RnKappaIndexOmegaOmega` | `RnIndexOmegaOmega` | A-R1088 |
| `R3BeyondCoreBound` | `R3CoreAgreement` | A-R1088 |
| `RnQ2Phi20TotalEncoder`, `RnPhiTwoZero` (first version) | `RnPhiTwoZero` | A-R1090 |
| `RnPhiOmegaZero`, `RnVeblenOmega` (first version) | `RnVeblenOmega`, `RnGammaZero` | A-R1090 |
| `RnChain2Veblen` | `RnChainVeblenCube` | A-R1090 |
| `RnBeyondCoreSerial` | `RnBeyondCoreOmegaSq` | line in the memo |
| `RnBeyondCoreInfiniteFork` | `RnBeyondCoreOmegaFork` | A-R1095 |
| `RnBeyondCoreOmegaSucc` | `RnBeyondCoreShiftWall` | A-R1100 |
| `RnTernaryOmegaSq`, `RnAckermannVeblen` | `RnSmallVeblenOrdinal` | A-R1101 |

**Filed after small repairs in proofs, provisional (3).** No statement was changed, no `native_decide`; the main theorems use only propext, Classical.choice and Quot.sound. The files as Gemini delivered them are in `as-delivered/`. In all three Gemini's header claims more than the file holds; the filed copies say so at the top. No target of the roadmap uses them.

| Module | What is there | What the header claims and the file does not have | Repair |
|---|---|---|---|
| `TransfiniteVeblenFundSys` | arithmetic on the codes below the large Veblen ordinal; for each good limit code a computable strictly increasing sequence of codes with supremum its value (`fsL1_good`, `fsL1_strictMono`, `iSup_eval_fsL1`) | the Bachmann property and the `FundSys` instance | a rewrite made explicit; a wrong name removed |
| `Wilken2026FundSeq` | `fseq` after Wilken (2026), its values at sums, theta terms and five examples; Bachmann property, regularity and Hardy hierarchy for abstract systems | that `fseq` is such a system (Corollary 3.11, Theorem 4.2) | three places in the proof of one example |
| `HardyVisibilitySVO` | a `FundSys` with the Bachmann property up to the small Veblen ordinal (`sysS`, `bachmannS`); the `InF5` tapes are valid | domination, surjectivity, Hardy visibility up to that ordinal | two side conditions; namespaces opened |

**Not filed (6, in `not-filed/`).** None has a consumer in the roadmap.

| File | Errors | Reason |
|---|---:|---|
| `RnDilatorBachmannHoward` | 3 | a proof on the dilator with an added top element is not finished |
| `CompilerTailLayerJump` | 3 | two timeouts and what follows from them; the target COMPILER is closed (A-R1564) |
| `RnBeyondCoreEps0` | 10 | type errors, and four test examples that `decide` shows to be false |
| `RnCarlsonPart2OrderReduction` | 16 | superseded by A-R1566 and A-R1580 |
| `RnElementaryNormalForms` | 16 | the subject is covered by `RnCarlsonWilken2012NormalForms` |
| `RnAdditiveCategoricity` | 48 | ADDITIVE waits for a decision on its signature |

**`JointPinsClosureNativeSweep.lean`.** Written by Antigravity (Gemini) in the night of 23 to 24 December (`e-native-sweep-handoff/NOTE.md`), last changed 24 December, 00:10. It contains neither `native_decide` nor `sorry`: "native" in the name means the pins. It does not compile (21 errors, the first in line 209, among them the unknown field `AnchoredPiece.toNative`), so the handoff note, which says that it was built, is wrong for this version. No module imports it. Dot took it over the same night: 40 of its 49 declarations stand word for word in `DotEClosureSubcapSweep`, which is filed; the rest are seven with another statement and two helper lemmas (`native_prefix_pin_immediate`, `native_subhorizon_pin_immediate`). Decision: superseded. A copy is in `not-filed/`; the original in `lean/` was not touched, it can be taken away.

## 3. What is kept here

- `memos/` (7): the round-5 stability check on P2; the two memos on `longMinimum 1` and the large Veblen ordinal (their collapsing function is not fixed, see the disposition lines); three memos of 14 December on the reflection diagram (first waves, θ-periodicity, descriptive complexity); a blueprint for a primitive recursive recognition of the V, W and B codes. All are paper claims, unchecked.
- `programs/` (44): the programs and outputs behind the memos of 13 and 14 December.
- `scratch/`: `decls.py` (comparison of declarations), `memos.py`, `memos2.py`, `table.py` (the table), `check-lib.sh` (as `tools/check.sh`, with the same guard and queue, but against the official build, because the mirror lacks imports of these files).

`texts.py` has one new paragraph for `PROVISIONAL-GEMINI.md` (the three filed modules).

## 4. Build

The three modules compiled one by one with `scratch/check-rep.sh`, then with the official build: 4202 jobs, no error (`scratch/build-summary.log`). 36 theorems and definitions printed: propext, Classical.choice, Quot.sound only. Each module has a namespace of its own, so there is no name clash. No joint import with all modules was run; that is for the next full build. The error counts of section 2 are from a run of today (`scratch/checks-not-filed.txt`); they are the same as on 18 December.

End modules for the root: `TransfiniteVeblenFundSys`, `Wilken2026FundSeq`, `HardyVisibilitySVO` (nothing imports them).
