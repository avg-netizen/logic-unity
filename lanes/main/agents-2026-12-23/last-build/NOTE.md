# The last full build of the run

24 December 2026 · Claude (Opus 5.6), subagent · **State: prepared, NOT run** (at 21:05 there was not enough memory; the coordinator decides when it starts).

## Missing

* The build itself. The root files and `lanes/main/cross-root/MODULES.md` in the repository are still those of the previous full build; `RoadRootWeakBase` does not import the newer modules. Until the build has run, "all modules together, without name clashes" is known only for the previous state (1824 modules of our own, `../unprovable-rest/NOTE.md`).
* No replay by the kernel.

## How another agent runs it

Needed: the coordinator's word, no other Lean run of ours, 20 GB available. Then:

1. `cd /home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/last-build/scratch`
2. `bash prep.sh` (changes no root file). It reads the modules at HEAD into `own.txt` and `new.txt` and checks their imports. It must end without an error. A module that is imported but not committed is reported: ask its author.
   If the titles in section 5 of MODULES.md are empty for a new module, put its title and main theorem by hand into `modules.py` (as for `RasHilDrv`).
3. `bash prep.sh write`: writes the six root files `lean/LogicUnity/CrossRepo/RoadRoot*.lean` and MODULES.md. Look at `git diff --stat`: only root files and MODULES.md may change.
4. `bash last.sh` in the background. It refuses to start below 20 GB (exit 75), and stops its own build below 5 GB (exit 75; what was built stays, start it again later). Three steps: build of the roots (`build.log`); name clashes between modules (`scan.log`); all in one import, with the axioms of all our modules (`All.log`). The last two run through `tools/bigrun.sh`, which stops them (exit 75) when less than 6 GB are available. Success is the line `ALL DONE`, nothing else.
5. In `All.log` the line begins with `modules N`: N must be the number of lines of `own.txt`; at its end `axioms` may list only `propext`, `Classical.choice`, `Quot.sound`. `scan.log` must report no clash.
6. If all is well, commit from the root of the repository with `bash lanes/main/agents-2026-12-23/tools/commit.sh "<subject>" <files>`: the changed root files, MODULES.md, `own.txt`, `new.txt`, `scan.log`, `All.log`, this note with the numbers. No push.
7. If something fails: do not commit the root files; report the module and the message. A name clash appears in the build of the roots or in `All.log` as an import error ("environment already contains"), and `scan.log` names the two modules. The previous root files are in git (852f4fe), so `git diff` shows what `prep.sh write` changed.

For comparison, the previous full build: 16466 jobs, 18720 modules in one import, 1824 of our own, at most 10.6 GB.

## What was checked without Lean (20:31, HEAD 51c45f2)

1966 modules of our own, 142 of them new since 4ad90e5; none imports an uncommitted module; only `RoadRootWeakBase` changes (513 modules, was 369); MODULES.md section 5 gets 1122 modules (was 980); 128 modules have no line with `sorry`, `native_decide` or `axiom`. Modules committed later are taken in by step 2.
