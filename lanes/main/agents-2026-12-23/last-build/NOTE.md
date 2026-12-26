# The last full build of the run

24 December 2026 · Claude (Opus 5.6), subagent · **State: the full build PASSED at 22:26:54, on the main machine, state e6750b9.**

## Missing

* No replay by the kernel. The axioms are read from the compiled files.
* The build compiles only what had changed; everything else was taken from earlier builds on this machine.
* Modules committed after e6750b9 are not in it.

## Result

| | |
|---|---|
| modules of our own | 2063 (239 new since the previous full build, 1824) |
| build of the six roots | exit 0, 16705 jobs, 22:26:05 to 22:26:18 |
| name clashes | 0, over 2057 modules before the build (`scratch/scan-own.log`) and over the roots after it (`scratch/scan.log`), until 22:26:23 |
| all in one import | 18959 modules, until 22:26:54 |
| axioms of all constants of our modules | `propext`, `Classical.choice`, `Quot.sound`, no other (229386 constants reached, 159478 of them theorems) |

The peak of memory of the whole run was not measured; 22 to 23 GB were available at the start and between the steps, and the guard did not stop anything.

**One failure before.** At 22:18, state fcc5c55, the build stopped at `RoadRootWeakBase`: `LogicUnity.CrossRepo.WeakBase.Uni.dHx` was defined in `RoadWeakBaseExprCod` and, with a different content, in `RoadWeakBaseKtOrdK`. kt-order renamed the second to `dHxK` (e6750b9). A partial run without the three modules concerned (`scratch/*-part*`, 22:21 to 22:23) had found nothing else.

## How another agent runs it

Needed: the coordinator's word. Default is the main machine (its processor is about 12 times faster than the T14's at present). Then:

1. `cd /home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/last-build/scratch`
2. `bash prep.sh` (changes no root file). `BASE=<commit> bash prep.sh` fixes the state if other lanes commit meanwhile; `SKIP` in `prep.sh` names committed modules that stay out; modules by Dot and Gemini that are to be counted stand in `filed.txt`, and those to be imported by name in the lists `X`, `XD`, `XO` of `roots.py` and `rest.py`. It reads the modules at HEAD (or `BASE`) into `own.txt` and `new.txt` and checks their imports. It must end without an error. A module that is imported but not committed is reported: ask its author.
   If the titles in section 5 of MODULES.md are empty for a new module, put its title and main theorem by hand into `modules.py` (as for `RasHilDrv`).
3. `bash prep.sh write`: writes the six root files `lean/LogicUnity/CrossRepo/RoadRoot*.lean` and MODULES.md. Look at `git diff --stat`: only root files and MODULES.md may change.
4. `bash ./lrun.sh --run Scan.lean own-noroot.txt scan-own.txt`: name clashes between all modules, before the build (`own-noroot.txt` is `own.txt` without the lines `RoadRoot…`; every module must be compiled already). Then `bash last.sh` in the background: it starts only with 20 GB available, and `tools/guard.sh` stops it, and nothing else, below 8 GB. Three steps: build of the roots (`build.log`), name clashes (`scan.log`), all in one import with the axioms (`All.log`). Success is the line `ALL DONE`, nothing else.
   `bash last.sh part` does the same for the lists `mods-part.txt`, `own-part.txt`, `All-part.lean`, without modules that are known to fail. It is not the full build.
   **On the T14** only if the main machine has no memory: `bash last14.sh start` in the background; `bash last14.sh state` shows the state; at the end `bash last14.sh fetch`. It sends HEAD, the six root files and the lists, and runs `r14.sh` there under the limit of 19 GB for all Lean runs on that machine. Three steps: build of the roots (`build-tail.txt`); name clashes between modules (`scan.log`); all in one import, with the axioms of all our modules (`All.log`). Success is the line `END ALL DONE` in `state.txt`, nothing else. If `state.txt` has no line with END and `last14.sh state` does not say `active`, the run was ended from outside (memory, login): start it again, what was built stays.
   The build there uses `lake build --old`, as `tools/t14.sh` does: only files that changed, or have no compiled form there, are compiled. A module is then not compiled again because something it imports has changed. Our modules are hardly ever changed after they are committed (`KtOrdK` was, on 24 December); after such a change build the modules that depend on it without `--old`; but say "with --old" when the result is reported. Without `--old` the T14 compiles most of the project again.
5. In `All.log` the line begins with `modules N`: N must be the number of lines of `own.txt`; at its end `axioms` may list only `propext`, `Classical.choice`, `Quot.sound`. `scan.log` must report no clash.
6. If all is well, commit from the root of the repository with `bash lanes/main/agents-2026-12-23/tools/commit.sh "<subject>" <files>`: the changed root files, MODULES.md, `own.txt`, `new.txt`, `scan.log`, `All.log` (from the T14 also `state.txt`), this note with the numbers. No push.
7. If something fails: do not commit the root files; report the module and the message. A name clash appears in the build of the roots or in `All.log` as an import error ("environment already contains"), and `scan.log` names the two modules. The previous root files are in git (852f4fe), so `git diff` shows what `prep.sh write` changed.

For comparison, the build before this one: 16466 jobs, 18720 modules in one import, 1824 of our own, at most 10.6 GB.

## Build of 24 December, 23:14 to 23:28, with the inbox

Passed on the main machine, **state 122d478**: six roots, 16873 jobs, exit 0; 0 name clashes over 19127 modules; one import of all 2205 modules of the list `own.txt`, which since this build also holds the 136 modules by Dot and Gemini in `scratch/filed.txt`; axioms of all their constants: propext, Classical.choice, Quot.sound. New since e6750b9: Dot's 119 modules of 24 December, 14 of Gemini's 15 (not `GeminiCrossRootOrdECallOut`, which needs 12.3 GB), three old ones, `patterns-lean`. Not in it: `gamma-upper`, `fu-upper`, `finite-tapes-strength`. The numbers are in `scratch/{build-tail.txt,scan.log,All.log}`. No kernel replay.

## Build of 25 December, 00:16 to 00:17, with the modules of the lanes

Passed on the main machine, **state 886f5d2**: six roots, 16916 jobs, exit 0 (20 seconds: the lanes had compiled their modules before); 0 name clashes over 19170 modules, before the build (19163 modules) also 0; one import of all 2248 modules of `own.txt`; axioms of all their constants (242343 reached, 170133 of them theorems): propext, Classical.choice, Quot.sound. New since 122d478: 43 modules, `RoadWeakBaseGamUp*` (18, end module `GamUpFin`), `RoadWeakBaseFuUp*` (4, `FuUpSep`), `RoadWeakBaseFinGam*` (21, `FinGamCon`). Not in it: `GeminiCrossRootOrdECallOut` (memory), `RoadPatMat*`, `RoadWeakBaseKtUp*`, and everything uncommitted. No kernel replay.

## Build of 25 December, 00:28 to 00:31, with the matrices, the finite form for tapes and four modules on E

Passed on the main machine, **state 5584b85**: six roots, 16932 jobs, exit 0; 0 name clashes over 19186 modules, before the build (19179 modules) also 0; one import of all 2264 modules of `own.txt`; axioms of all their constants (243334 reached, 170990 of them theorems): propext, Classical.choice, Quot.sound. New since 886f5d2: 16 modules, `RoadPatMat{Def,Anc,Copy,Std,Refl,Val}` (end `Val`), `RoadWeakBaseFinGam{Ht,HtQ,HtVal,End,Flm}` and `RoadWeakBaseFinNmLab` (end `FinGamFlm`), and `JointPinsClosure{WallLimit,TransfiniteEngine,OmegaMulTower,OmegaSqCompression}` (end the last; author unknown, provisional, N:check-e-wall-limit). Not in it: `RoadWeakBaseKtUp{Low,Name,Sen,Val}` (committed, lane still at work), `RoadPatMatCov*`, `GeminiCrossRootOrdECallOut` (memory), and everything uncommitted. No kernel replay.

## Build of 25 December, 00:57 to 00:59, with the lanes up to dd19da6

Passed on the main machine, **state dd19da6**: six roots, 16966 jobs, exit 0; 0 name clashes over 19220 modules, before the build (19213 modules) also 0; one import of all 2298 modules of `own.txt`; axioms of all their constants (245262 reached, 172591 of them theorems): propext, Classical.choice, Quot.sound. New since 5584b85: 34 modules, `RoadWeakBaseKtUp*` (15, ends `KtUpSen`, `KtUpCEnd`), `RoadWeakBaseFinCod*` (8, end `FinCodPi2`), `RoadWeakBaseLadOrd*` (3, `LadOrdType`), `RoadWeakBaseMaxTy*` (3, `MaxTyTape`), `RoadPatMat{Gap,HunRow,Hun,HunWo}`, `RoadPatOrdTrans`. Not in it: `RoadPatMatCov`, `RoadPatMatCovVal` (committed, but the claim `cover-order-matrices` is still open), `GeminiCrossRootOrdECallOut` (memory), and everything uncommitted. No kernel replay.

## Build of 25 December, 01:14 to 01:18, with the use of the ladder and the covering of matrices

Passed on the main machine, **state db369e2**: six roots, 16974 jobs, exit 0; 0 name clashes over 19228 modules, before the build (19221 modules) also 0; one import of all 2306 modules of `own.txt`; axioms of all their constants (245666 reached, 172896 of them theorems): propext, Classical.choice, Quot.sound. New since dd19da6: 8 modules, `RoadWeakBaseLadUse{Gen,Tape,Cone}`, `RoadPatMatCov`, `RoadPatMatCov{Val,Two,Fin,Wqo}`. Not in it: `GeminiCrossRootOrdECallOut` (memory) and everything uncommitted.

## Kernel replay of all own modules, 25 December, 01:19 to 03:08

**Passed: all 2300 modules of `own.txt` at db369e2 without the six root files, exit code 0 for each, no failure, none over the limit of 6 GB.** `leanchecker` of the toolchain (4.32.0-rc1) sent every constant of each module through the kernel again, on top of its imports as compiled. This covers also the modules of the earlier builds above that say "No kernel replay".

* **Compiled files against sources:** for all 2300 the hashes of the source and of the compiled file are those in the trace of the build (`recheck/scratch/Fresh.lean`, `../replay-all/scratch/fresh.log`); the sources are unchanged since db369e2.
* **Control:** a proof of `False` entered past the kernel is rejected (`control.txt`).
* **Cost:** one process at a time for the first 43 modules, then three side by side; 17829 seconds of run time in all; at most 127 seconds (`RoadRecoverOne`) and 3.7 GB of anonymous memory (`RoadCrossRootOpsCountMap`) for a module.
* **Not covered:** the imports are trusted: Mathlib, the toolchain, projects next door, and 5649 modules of this project under ours that are not in `own.txt` (1097 of them by name of Dot or Gemini). A part of these was replayed on 23 December, state 180db11 (`recheck/NOTE.md`). `leanchecker` accepts axioms (for those see the full build) and skips `unsafe` and `partial` constants; it is the same kernel, not a second one. The root files only import. `GeminiCrossRootOrdECallOut` and what was committed after db369e2 are not in it.
* **Files:** `../replay-all/scratch/`: `results.tsv` (each module with exit code, time, memory), `worker.sh`, `guard3.sh`, `state.py`. For a later state: put the new modules into `list.txt`, start `worker.sh 1 c`, `2 c`, `3 c` (a new letter each time); what is accepted and has not been compiled again is skipped.

## Build of 25 December, 03:12 to 03:13, with the additive patterns

Passed on the main machine, **state 83ceb55**: six roots, 16981 jobs, exit 0; 0 name clashes over 19235 modules, before the build (19228 modules) also 0; one import of all 2313 modules of `own.txt`; axioms of all their constants (246068 reached, 173242 of them theorems): propext, Classical.choice, Quot.sound. New since db369e2: 7 modules, `RoadPatMatAdd{Core,Sum,Refl,Step,Top,Diag,F4}`; of `RoadPatOrd*` only `RoadPatOrdTrans` exists, and it was in the build before. Not in it: `GeminiCrossRootOrdECallOut` (memory) and everything uncommitted.

## Kernel replay of the new modules and of the modules underneath, 25 December, 03:13 to 04:27

**Passed: 1497 modules, exit code 0 for each, no failure, none over the limit of 6 GB.** With this every module of `own.txt` at 83ceb55 (2307 without the six root files) and every one of the 5650 modules of this project under them has been through `leanchecker` or, on 23 December, through the same function of the kernel replay (`recheck/scratch/Whole.lean`).

* **New own modules:** the 7 `RoadPatMatAdd*`.
* **Underneath:** 5650 modules `LogicUnity.*` (by `import` lines). 4160 count from 23 December: replayed then, and their compiled files and those of all project modules under them are byte for byte the same now (compared with the copies `recheck-two` to `recheck-six`). The other 1490 were replayed now: 1448 were in no round of 23 December, 42 had been left out there because they cannot be loaded together with the rest. No module replayed on 23 December has a changed compiled file.
* **Compiled files against sources:** for the 5650 and the 7 the hashes agree with the trace of the build, 0 differences (`../replay-all/scratch/fresh-c.log`).
* **Cost:** three side by side, 11074 seconds of run time; at most 128 seconds (`WilkenBridgePostLandmarkFirstBandNativeWalls`) and 3.7 GB (`GeminiCrossRootEpsTransfinite`).
* **Still trusted:** Mathlib, the toolchain and the neighbouring projects (437 modules of these are used; their compiled files are the ones that were replayed on 23 December, but their sources were not compared). The limits of `leanchecker` named above hold here too. Not in it: `GeminiCrossRootOrdECallOut` and what was committed after 83ceb55.
* **Files:** `../replay-all/scratch/`: `under.py` (finds the modules underneath and what is due), `under.txt`, `todo.tsv` (with reasons), `list-c.txt`, `results-c.tsv`. For another list: `LIST=<file> worker.sh N <new letter>`, `state.py <file>`.

## Build of 25 December, 14:14 to 14:16, with the inbox of 25 December

Passed on the main machine, **state 5d700f4**: six roots, 17334 jobs, exit 0; 0 name clashes over 19588 modules, before the build (19581 modules) also 0; one import of all 2643 modules of `own.txt`; axioms of all their constants (271541 reached, 194437 of them theorems): propext, Classical.choice, Quot.sound. New since 83ceb55: 330 modules.

* **Ours, 43:** `RoadIblp*` (20, end `RoadIblpFive`), `RoadWalls3*` (4, `RoadWalls3SecondLimit`), `RoadDisplay*` (3), `RoadMatrix*` (3), `MatrixTape*` with `ParentMatrix` (10, `MatrixTapeCore`), `MatrixValue`, `QiControl`, `QiUnprovable`. The last 13 do not begin with `Road` and are now in `scratch/filed.txt`, so that they count.
* **Dot, 235:** `DotWalls3EpsilonRoof*` (132), `DotWalls3Transfinite*` (30), `DotRankD2Outer*` (22), `DotRankRelativeMacro*` (16), `DotWitness{ForkRecord,GeneralRecord}*` (24), `DotIClosureCorePredecessor*` (11).
* **Gemini, 52:** 23 `GeminiRecover*`, the 28 end modules of N:integrate-gemini-9, `GeminiPatOrdLimitThreeAdditive`.

The end modules by Dot and Gemini stand by name in the root files (`roots.py`, `rest.py`). Section 5 of `MODULES.md` has the single lines, and in 5.12 one line per group. Not in it: `GeminiCrossRootOrdECallOut` (memory), `RoadPatMatAddChain` and `RoadPatOrdNotCN` (committed during the build), and everything uncommitted.

## Kernel replay after the seventh build, 25 December, 14:16 to 14:45

**Passed: all 353 modules that were due for the state 5d700f4, exit code 0 for each, no failure, none over the limit of 6 GB.** With this all 2637 modules of `own.txt` without the six root files, and all 5673 modules of this project under them, have a replay with the present compiled file (`under.py`: 0 due).

* **What was due:** the 330 new modules and 23 older ones that come in under them for the first time (most of them `Walls3*`). No module replayed before has a changed compiled file.
* **WALLS3:** `RoadWalls3CoverExact` (dc60058, after the build) was replayed first, at 14:20, with the 23 modules under it that were due (`list-e.txt`); the other 494 under it were replayed before. `walls3 : HardWallConverseN 3` has no hypotheses and uses propext, Classical.choice, Quot.sound (`prio-ax.log`).
* **Also replayed, not in the build:** `RoadWallsDef`, `RoadPatOrdNotCN`, `RoadPatMatAddChain`, `RoadIblpHeight`.
* **Compiled files against sources:** 0 differences for the 353 and for the 24 of WALLS3 (`fresh-d.log`, `prio.log`); not compared for `RoadPatOrdNotCN`, `RoadPatMatAddChain`, `RoadIblpHeight`.
* **Cost:** two side by side; at most 101 seconds (`DotIClosureCorePredecessorBandRestore`) and 2.3 GB (`GeminiCrossRootCovECovADisagree`).
* **Still trusted:** as before Mathlib, the toolchain, the neighbouring projects.
* **Files:** `../replay-all/scratch/`: `todo-d.tsv` (reasons), `list-d.txt`, `list-e.txt`, `list-f.txt`, `results-d.tsv`. `under.py` now looks at the own modules too and counts the replays of 25 December. `NW=2` sets two workers, `WAIT=0` lets a short urgent list run beside the lanes. The replay now stops below 10 GB of available memory (`guard3.sh`; the shared guard still at 8).

## Build of 25 December, 18:57 to 18:58, evening

Passed on the main machine, **state e7792ed**: six roots, 17469 jobs, exit 0; 0 name clashes over 19723 modules, before the build (19716 modules) also 0; one import of all 2767 modules of `own.txt`; axioms of all their constants, end theorems included (281781 reached, 201391 of them theorems): propext, Classical.choice, Quot.sound. New since 5d700f4: 124 modules.

* **Ours, 101:** 99 `Road*` (groups in `MODULES.md`, 5.12) and `BoundedForm`, `QiForm`.
* **Gemini, 23:** 20 `GeminiRecover*`, `GeminiPatOrdLSRIncomplete`, `GeminiSeedJ11J13Order`, `GeminiWallsCrossingGeTwo`.
* **Changed:** the heads of `RnCarlson2001Sec6Amalgamation`, `RnCarlsonPart2SecondRecurrence`, `RnWilken2007Assignment`, `RnWilken2007SkolemHull`.
* **Words in the code** (comments and strings left out) of all 134 new or changed files, `GeminiTrackAInvPullback` and the root files among them: no `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `opaque`, `partial`, `implemented_by`, `extern`, `csimp`, `skipKernelTC` (`scratch/words.py`, `words.log`).
* **Not in it:** `GeminiCrossRootOrdECallOut` and `GeminiTrackAInvPullback` (memory; the second was built and replayed on the T14, N:zfc-d-lower), and everything uncommitted.
* **`MODULES.md`:** section 5.12 (groups) is written by hand since N:integrate-gemini-12; `modules.py` now keeps its text. New single lines in 5.9.

## Kernel replay after the eighth build, 25 December, 18:59 to 19:39

**Passed: all 141 modules that were due for the state e7792ed, exit code 0 for each, no failure, none over the limit of 6 GB.** With this all 2761 modules of `own.txt` without the six root files, and all 5684 modules of this project under them, have a replay with the present compiled file (`under.py`: 0 due).

* **What was due:** 123 modules without a replay so far, and 18 that had been compiled again since their replay in the afternoon. 136 of the 141 are own modules, 5 stand underneath (`Rn*`).
* **Compiled files against sources:** 0 differences for the 141 (`fresh-g.log`).
* **Cost:** one at a time through the shared guard, 1222 seconds of run time in all; at most 145 seconds (`RoadWalls3UniqueCore`) and 0.4 GB (`GeminiRecoverZeroBitCoinc`). The T14 was not needed.
* **Still trusted:** as before Mathlib, the toolchain, the neighbouring projects.
* **Files:** `../replay-all/scratch/`: `todo-g.tsv` (reasons), `list-g.txt`, `results-g.tsv`. `state.py` corrected: if a module was replayed twice, the line for the present compiled file counts; before, it could report such a module as due although it was done, never the other way round.
