# A map of the library, and the plain results replayed from nothing

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-library-map`. Result: [`lanes/main/cross-root/MODULES.md`](../../cross-root/MODULES.md). No module was changed.

## 1. How the page is made
`scratch/make.sh` writes it again for the present commit (about three minutes; everything has to be built).

| File | What it does |
|---|---|
| `Edges.lean` | reads which constant of the project names which, from the compiled files |
| `Uses.lean` | which modules a module uses, Mathlib included, with those the compiler recorded for tactics and notations |
| `maplib.py` | finds the main results: `mainResults`, `moreResults`, `arithResults`, `rootResults`, `mainQuestion_iff`, `TreeGap.gap_theorem`, and each theorem whose name stands in backticks in the row CROSS-ROOT or in the stage table of ROADMAP.md. Names that occur in several modules are assigned by hand (`MEANT`) |
| `lines.txt` | **by hand**: sections, and one line in words for each module |
| `guess.txt` | **by hand**: what a module seems to be that no main result uses |
| `imports.py`, `try.sh` | imports that are not needed; the worst ones compiled without them |
| `make.py` | the page. New modules appear under "Not yet sorted" and "Not yet judged" until a line is added |

The theorem named in a line: a main result if the module has one; else the first theorem in bold in the header, else the first one named there, else the last one of the file.
Lines in words follow the header of the module and its theorems; the proofs were not read. For about fifteen modules with a short or missing header the theorems were looked up.

**Control** (`scratch/Control.lean`): the same question asked in the loaded environment gives for `arithResults` 355 and for `mainQuestion_iff` 9 modules, the same modules as here; for `mainResults` 323 against 322, the difference is one theorem that the compiler generated in two modules.

## 2. What it shows
At commit e3f4502, 716 modules, 203871 lines, 13964 theorems:
- 522 modules lie under a main result; 71 more only under the collections (`Main…`); 123 under neither. Of the theorems 7787 lie under a main result.
- 122 of the 194 unused modules are still imported by files of the main results. "Unused" is about proofs, not about builds.
- The guess for the 194: 26 superseded (first compiler for Mixed tapes, translators by search, entry points of the first rounds), 40 tests and examples, 7 for the tool, 17 collections, 104 side results.
- Imports: 223 repeated, 43 not needed (`imports.log`, section 4 of the page). Odd ones: `OpsNote`, a file on sequences below ε₀, imports the command-line tool `Tool`; `OpsCall` imports the examples `OpsFundEx`.
- `mainResults`, `moreResults` and `arithResults` share most of their modules. Measures (2.22), Track A (2.23) and the gap theorem over mathlib (`TreeGap`) stand apart.

**Later state** (b936995, 825 modules, 15890 theorems; page made again with `corrections-apply`): 626 under a main result, 57 more only under the collections, 142 under neither. The program now also reads `cross-root/STATE.md` and `stage-3/STATE.md`, where the long rows of ROADMAP.md went, and counts `jointResults`, `countResults`, `baseResults` and `benchmark` as main results.

## 3. Limits
- A tactic, a notation, `open`, and steps that hold by definition leave no trace in the proofs. `MainCompTac` therefore looks less used than it is.
- The stages 0+, 4 and 5 of ROADMAP.md name no theorem of the library, stage 0 and stage 2b name modules only. What stands behind them is under the letter C (`MainStage…`).
- "Superseded", "side result", "test" are guesses from the headers. Unused is not the same as removable.

## 4. The plain results replayed with Mathlib and the toolchain
`leanchecker --fresh` takes a module and everything below it, Mathlib and the toolchain included, and checks each declaration again in an empty environment (`scratch/fresh.sh`, `fresh.log`; one module at a time through `bigrun.sh`).

| Module | Modules replayed | Time | Memory | Result |
|---|---|---|---|---|
| `RoadCrossRootPlainMainProof` | 8022 | 1651 s | 8.3 GB | passed |
| `RoadCrossRootPlainMoreProof` | 8106 | 1654 s | 8.2 GB | passed |
| `RoadCrossRootPlainArithProof` | 8112 | 1495 s | 8.5 GB | passed |

- The compiled files were those of commit 3abdefe. `PlainArith.lean` and `PlainArithSeq.lean` were changed after it (7084233: `SeqOne` and `NatSumKnown` in a stronger form); this run does not cover that.
- It is the same kernel as in the build, not a second, independent one.
- The first attempt at 13:05 was stopped for lack of memory because another large check was running; that says nothing about the proofs.
