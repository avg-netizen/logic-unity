# explore-1, B: integration and cleaning of the whole repository

24 December 2026, Claude (Opus 5.6), subagent. Reading only: nothing filed, no page or module changed. Counts are by script (`scratch-B/`). CROSS-ROOT, the moving levels and the programme file are in `C.md`, `D.md`, `E.md`; their texts are not repeated.

## 1. Unlocked

**Nothing.** The only delivery after the last filing is Dot's on a blocked row (3.2); its author says the target stays open. No page, roadmap file or "Since then" column mentions the filings of 23 (17:02) and 24 December. By the user's new rule the results of Gemini in them go **only into a provisional draft** until an agent has checked them; `C.md` section 3 and the row-21 part of `D.md` are such texts.

## 2. What already rests on Gemini

"By Gemini": 70 modules `Gemini*`, and 275 named in the head of a note whose author is Gemini Web or Antigravity. 28 more notes with joint authors are not counted, and a note that names no module is missed, so the counts are lower bounds.

**The risk is in the words.** All of it is built and Lean checks the proofs; what can be too strong is a header, a note, or a definition that says less than its name. One case is on record: `finite-proof-audit` found that the header of `GeminiFiniteProofWired` claims not to use ranks of tapes, but it did, through one lemma (since avoided in `RoadFiniteProofAudScope`).

**Places in the documents** (all with line: `scratch-B/gemini-places.txt`). Every one is stated as settled; "reports" stands only in `cross-root/STATE.md`:59–60. At no place is a second reader recorded for the Gemini result itself.

| File | Lines | What | Read by somebody? |
|---|---|---|---|
| ROADMAP.md | 65 | ranked β-calculus, A-R2313 | none found; the text says "not tested against requirement 5" |
| DETAILS | 124, 151 | order type of positions, A-R2285; A-R2313 | A-R2285: rebuilt and checked by an earlier session on 20 December (`full-i1-2026-12-20/PROGRESS.md`:23; build and axioms, no reading of the definitions recorded); A-R2313: none found |
| DETAILS | 47 | `categoricity_orderOne`, under our `rf_core` | none recorded |
| DETAILS | 345 | Mitchell rank, A-R1495 | audits 18 to 24 are cited for the whole paragraph |
| DETAILS | 525 | `GeminiFiniteProof{L1,L2,S2,Wired}` | yes, `finite-proof-audit`: statements and definitions |
| DETAILS | 635, 648, 650, 651 | A-R2131, 1589, 1810, 1493, 1494, 1564, 1588 | none recorded at the place |
| I1-PROGRAMME.md | 56 to 172, 14 lines | 64 citations, most in the table (64, 67, 69, 70) | none recorded |
| the five EXPOSITION pages, START-HERE, `stage-3/STATE.md` | – | no citation of a Gemini note or module | – |

**Our modules that import a `Gemini*` module.** Directly two: `RoadFiniteProofAudScope` (`…Wired`) and `RoadMixedCostChain` (`…S2`). Through them 168 more: 130 of RCA₀, 36 of Mixed, 2 of the finite proof (`gemini-modules.log`). Few use it: 291 theorems rest on one of the four (134 Mixed, 70 CROSS-ROOT, 46 RCA₀, 41 finite proof).

**With the modules known only by note**, about 16,000 of our 71,000 theorems rest on Gemini's work, 12,082 of them in CROSS-ROOT. Most enter by `PointerCoverExactCompare` (A-R2285: the expressions and the comparison of the Mixed calculus), then `RnKunenCoiterationFodor` (mostly the abbreviation `Pt`), `WilkenBridgeRelativeGammaZero`, `AppFiniteCriticalAction`, `RnRespectingForestWQO`, `LaverDoughertyJech`. For the results on the pages:

- *Nothing by Gemini:* `rca_main`, `kt_cod_prv`, `cov_nt_prv`, `nd_pat_prv`, `nd_pa_prv`, `flmAr_paAr_prv`, `ktl_nat`, `mrp_rep`, `limit_compare_theta`, `two_kappas`.
- *Only in the proof:* the CROSS-ROOT collections. Their statements (`MainQuestion`, `MainResults` and seven more) contain no definition by Gemini, so a wrong word there cannot make them say something else. The same holds for `ffmArSent_nat`.
- *Also in the statement:* `rf_core` (the core as defined in `RnCategoricity`). `benchmark` rests on the same module and `clos_rep` on `RnKunenCoiterationFodor`; I did not separate statement from proof there.

**Suggested check, by another agent:** the definitions and headers of `PointerCoverExactCompare`, `RnCategoricity`, `PointerCoverBetaCalculus`. They carry the most weight, or a page cites them and nobody is recorded as having read them. Small to medium. None is a row of the blocked list; the first concerns the comparison of Mixed tapes, so the main thread should decide who reads it.

## 3. Integration and cleaning

1. **750 commits exist only on this machine.** Last push 23 December, 17:02; since then 821 new Lean files, 226,000 lines. One push; **the user decides**.
2. **69 modules `DotIClosurePositiveRepair*` and 44 memos** in the inbox. Dot, row 4, claim DONE 07:58. All 69 compiled here in order, axioms at most the usual three, no `sorry`, and they load together. A filing like `inbox-2026-12-24-b`; small; the main thread orders it.
3. **`JointPinsClosureNativeSweep.lean`** (agy, row 5): the only untracked module, does not build according to both filing notes. Its claim is the only one of about 1,450 that still says CLAIMED, untouched since 23 December. Ask the user whether agy still runs; if not, archive it outside `CrossRepo`.
4. **No root file covers our results.** The default target reaches 1460 of 13,260 modules and none of `Road*`, `Dot*`, `Gemini*`, `JointPins*`; CI does not run on this branch. Five new files would do, one for each track, importing its end modules: RCA₀ 18, Mixed 6, one measure 50, Track A 3, CROSS-ROOT 27. Nothing existing changes (`clean-up/scratch/All.lean` shows that they load together). Small; serves no obstacle.
5. **Two committed modules do not compile**, neither imported by anything: `O1Gain2Simulation` (a draft; A-R1099 says so) and `Wilken2021CofLimit` (18 lines of `#check`; its report wanted it left out). Both can be moved out of the library. The other 230 unbuilt or stale modules in my list now build. 2,808 old ones in `Lanes/` have no compiled file and were not tried; about 610 of these lie under the default root. `RoadFiniteProofOrder` is an unfinished draft without users.
6. **Copies.** 2,529 statements stand in more than one module, mostly helpers inside old lanes (`scratch-B/dup.txt`; text only). Merging would change finished modules for no gain.
7. **`cross-root/MODULES.md`** is of 23 December 15:30; 433 of 1258 modules are missing. The program exists, the words are by hand. Medium.
8. **About 1,700 untracked files, 330 MB**, nearly all our logs and drafts. A line in `.gitignore` for scratch logs is enough.
9. **Branches and worktrees: nothing outside.** All ten other branches have 0 commits of their own; both worktrees are clean; no stash.

**Texts (a), resting on nothing by Gemini.** Each old text occurs once:

- `README.md`. Old: "Private. Opened 2026-12-09." New: "Private. Opened 2026-12-09. **Current state and targets: [`ROADMAP.md`](ROADMAP.md).** The rounds below end on 14 December 2026."
- DETAILS. Old: "Current holders: `_Inbox/gemini/logic-unity/ACTIVE-LANES.md`." New: "Current holders: the claim files, `_Inbox/gemini/logic-unity/claims/`." `ACTIVE-LANES.md` itself is out of date (it calls FINITE PROOF unclaimed, though `kt_cod_prv` is proved); it is shared, so the main thread should decide.
- ROADMAP.md, stage 2b. Old: "and below φ(1,0,0,0) [Lean, second reader N:audit-combined-30; N:lower-phi])". New: "and below φ(1,0,0,0) [Lean, second reader N:audit-combined-30; N:lower-phi]; and then neither PAT nor the usual Peano arithmetic derives a contradiction [Lean, `nd_pat_prv`, `nd_pa_prv`])"; "three implications" becomes "five".
- `stage-3/STATE.md`. Old: "whether the closure of `rep S` meets decision 7, whether decision 7 gets a condition on the maps (ROADMAP.md," New: "whether the closure of `rep S` meets decision 7 (ROADMAP.md,". That question was dropped (QUESTIONS.md).

**Texts (b), resting on Gemini:** none from me. If the user wants the rule applied backwards too, the lines of section 2 without a reader would get "Gemini reports" until they are read.

## 4. Not free, and why

- Pushing, and removing worktrees: the user's decision.
- Completing agy's module, judging Dot's 69, checking filed results on rows 7 to 21: blocked rows; another model.
