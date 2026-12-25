# The last full build of the run

24 December 2026 · Claude (Opus 5.6), subagent · **State: prepared, NOT run** (at 21:05 there was not enough memory on the main machine; it is to run on the T14, when the coordinator says so).

## Missing

* The build itself. The root files and `lanes/main/cross-root/MODULES.md` in the repository are still those of the previous full build; `RoadRootWeakBase` does not import the newer modules. Until the build has run, "all modules together, without name clashes" is known only for the previous state (1824 modules of our own, `../unprovable-rest/NOTE.md`).
* No replay by the kernel.

## How another agent runs it

Needed: the coordinator's word, and that no other long run of ours is on the T14. Then:

1. `cd /home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/last-build/scratch`
2. `bash prep.sh` (changes no root file). It reads the modules at HEAD into `own.txt` and `new.txt` and checks their imports. It must end without an error. A module that is imported but not committed is reported: ask its author.
   If the titles in section 5 of MODULES.md are empty for a new module, put its title and main theorem by hand into `modules.py` (as for `RasHilDrv`).
3. `bash prep.sh write`: writes the six root files `lean/LogicUnity/CrossRepo/RoadRoot*.lean` and MODULES.md. Look at `git diff --stat`: only root files and MODULES.md may change.
4. **On the T14 (default):** `bash last14.sh start` in the background; `bash last14.sh state` shows the state; at the end `bash last14.sh fetch`. It sends HEAD, the six root files and the lists, and runs `r14.sh` there under the limit of 19 GB for all Lean runs on that machine. Three steps: build of the roots (`build-tail.txt`); name clashes between modules (`scan.log`); all in one import, with the axioms of all our modules (`All.log`). Success is the line `END ALL DONE` in `state.txt`, nothing else. If `state.txt` has no line with END and `last14.sh state` does not say `active`, the run was ended from outside (memory, login): start it again, what was built stays.
   On the main machine (`bash last.sh`) only if the coordinator says so: it needs 20 GB at the start.
5. In `All.log` the line begins with `modules N`: N must be the number of lines of `own.txt`; at its end `axioms` may list only `propext`, `Classical.choice`, `Quot.sound`. `scan.log` must report no clash.
6. If all is well, commit from the root of the repository with `bash lanes/main/agents-2026-12-23/tools/commit.sh "<subject>" <files>`: the changed root files, MODULES.md, `own.txt`, `new.txt`, `state.txt`, `scan.log`, `All.log`, this note with the numbers. No push.
7. If something fails: do not commit the root files; report the module and the message. A name clash appears in the build of the roots or in `All.log` as an import error ("environment already contains"), and `scan.log` names the two modules. The previous root files are in git (852f4fe), so `git diff` shows what `prep.sh write` changed.

For comparison, the previous full build: 16466 jobs, 18720 modules in one import, 1824 of our own, at most 10.6 GB.

## What was checked without Lean (20:31, HEAD 51c45f2)

1966 modules of our own, 142 of them new since 4ad90e5; none imports an uncommitted module; only `RoadRootWeakBase` changes (513 modules, was 369); MODULES.md section 5 gets 1122 modules (was 980); 128 modules have no line with `sorry`, `native_decide` or `axiom`. Modules committed later are taken in by step 2.
