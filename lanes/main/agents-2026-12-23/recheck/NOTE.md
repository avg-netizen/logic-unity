# The compiled library checked again by the kernel

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-recheck`. No module was changed.

**Result [computation].** No error in any `RoadCrossRoot*` module that was in git at 3abdefe (699 modules). Five rounds: 5d254f7 (582 modules), 180db11 (660), b5a2e49 (685), 20e685c (696), 3abdefe (699); in the later ones `leanchecker` ran only on what was new or had a different olean.
- `leanchecker` accepts every module, each on top of its imports as they are in the oleans.
- The project as a whole, with only the toolchain and Mathlib (with its packages) trusted: 5257 project modules at 180db11, 225352 constants, no error. 55 modules are left out there (section 1).
- Axioms: only propext, Classical.choice, Quot.sound. No `sorryAx`, no trust in compiled code, no `unsafe`; no theorem rests on an opaque constant of the project.
- One name clash at that commit: `Calc.Gen.one_repr`; renamed since (section 3).
- 83 comment corrections were ready in one script (section 4). **Applied since**, 85 in 49 modules, commit 5792576: `corrections-apply/NOTE.md`.

For a later state, when everything is built: `scratch/again.sh <new tag> six` (last round: 5792576, 772 modules, no error, no name clash; afterwards `dependents.py`, see `corrections-apply/NOTE.md`, section 3) does all of this for HEAD and writes `scratch/round-<tag>/summary.txt`.

## 0. What was checked against what
- `scratch/Fresh.lean`: for all modules `LogicUnity.*` on which the family rests (3745, 4875, 4905, 4916, 4919) the hash of the committed source is the one in the trace of the build, and the hash of the olean is the one in the trace. In the later four rounds without exception.
  **Exceptions at 5d254f7**: `WqoFseg`, `WqoFwalk`, `WqoFzeta`, `WqoFprog`, `WqoOpen` had been built from changes that were not committed until later (the renaming `LastTerm` to `LastPow`). For these and `WqoFex`, which imports them, both versions were checked: the built one, and the committed one, compiled by `lean` into a folder of this lane.
- The other project modules in the closure (not `LogicUnity.*`, from the neighbouring projects) were replayed, but their sources were not compared with their oleans.
- The oleans were copied first (folders `agents/recheck-*` of the mirror), so later builds did not disturb the check.
- The mirror itself was only read. It is not complete: 17631 files of the closure are missing in it, and 21 oleans `DotCrossRoot{Gap,Junk}*` in it are older than the build (`scratch/mirror.log`). So the build folder and Mathlib's own folder were used.

## 1. What `leanchecker` does (read in its source; it has no help text, `--help` starts a run)
| Way | Shows | Does not show |
|---|---|---|
| `leanchecker M …` | every constant of `M` goes through the kernel again, on top of the imports as they are in the oleans; constructors and recursors are compared with those that the kernel makes. Finds declarations that were put into the environment past the kernel | nothing about the imports of `M`; axioms are accepted, `sorryAx` too; `unsafe` and `partial` constants are skipped; not whether the olean belongs to the source; it is the same kernel, not a second one |
| `leanchecker --fresh M` | the same for `M` and all it imports, Mathlib and the toolchain included, from an empty environment; one module only | the last four points |

Several modules in one call are checked side by side, each with its own imports. With 4 threads 12 modules needed over 16 GB; 2 threads were used.

`--fresh` was not run: Mathlib and the toolchain are trusted here. In its place `scratch/Whole.lean` uses the same function `replay` on all project modules together, on top of Mathlib. Left out (`scratch/skip2.txt`), since they cannot be loaded together with the rest or belong to others: `PlainWit` (section 3), `RealizeCompletion*`, `RealizeTapePointwise*`, and what rests on these, in the family `PlainWitOld` and `MainStage`, `MainStage2b`, `MainStage2c`, `MainStageRank`. These six family modules passed `leanchecker`, with their imports trusted.

Control (`scratch/tamper/Bad.lean`): a proof of `False` entered with `debug.skipKernelTC`. `#print axioms` says "does not depend on any axioms"; `leanchecker` rejects it. **So an audit of axioms alone would not find this.** No source of the family uses this option, nor `addDeclWithoutChecking`.

Stops that were not errors: three parts passed 16 GB, three were stopped when another program left under 6 GB free. All were repeated, some one module at a time, and passed (`scratch/replay.log`, `scratch/round-three/replay.log`).

## 2. Axioms
`scratch/AxAll.lean` reads the constants from the compiled files, all parts of the oleans, toolchain and Mathlib included (about 1010000 names, no unresolved reference), and follows every reference. Control `scratch/tamper/Ctl.lean`: sorry, `native_decide`, an axiom, `implemented_by`, `partial`, `unsafe` are all found.

| | Family at 3abdefe | All 5312 project modules at 180db11 |
|---|---|---|
| Constants | 59148 | 216562 |
| Theorems | 38352 | 134714 |
| Axioms declared, `unsafe` constants | 0, 0 | 0, 0 |
| Opaque, `partial` | 27, 867 | 30, 1884 |
| Theorems with no axiom | 4321 | 11547 |
| propext | 3155 | 10689 |
| Quot.sound | 24 | 59 |
| Classical.choice | 1 | 4 |
| propext, Quot.sound | 11687 | 40469 |
| propext, Classical.choice | 0 | 31 |
| all three | 19164 | 71915 |

- All `partial` constants are generated helpers `_unsafe_rec` for compiled code.
- The opaque ones are the `partial def`s of the front end `ToolMain` (17), of the tactic in `MainCompTac` (8) and two environment extensions there; no theorem reaches any of them. The tactic only builds proof terms, and these go through the kernel. Theorems reach four kinds of opaque constants, all of the toolchain or Mathlib: `Lean.opaqueId`, `String.Internal.append`, and two kinds of definitions that Mathlib wraps.
- No project module has an entry `implemented_by`, `extern` or `csimp`.

## 3. Names declared twice
`scratch/Dup.lean`, with the rule of the import itself (it merges only theorems with the same name, type and universe parameters), over the family and all project modules under it.
- **`Calc.Gen.one_repr`**: `PlainWit` and `WqoEex`, different statements. In the family `PlainWit` is imported by nothing; so only it cannot be loaded with `WqoEex` and what rests on that. **Settled afterwards**: at the user's request the theorem in `PlainWit` is now called `ofNat_one_repr` (done by the coordinator, after the rounds above), so the two modules load together. `PlainWit` has a new olean since; the next round has to replay it.
- `Calc.Gen.LastTerm` (`UniqTall`, `WqoFseg`) was a second clash at 5d254f7. It is gone since the renaming is committed.
- 145 theorems occur twice with the same statement, nearly all generated (`….eq_1` and the like). The import merges them.

## 4. The joined list of comment corrections
State before they were applied; the table now shows them as applied, with their lines (`corrections.py applied`).

`scratch/corrections.py`, table in `scratch/corrections.md`: 83 changes in 48 modules: the 40 of audit-9, `UniqTwice` (audit-12), `BasesLeast`, `OpsGrowCount` (audit-14), `BasesTameFive` (audit-15), the numbers of the rules in `BasesExactNew`, `BasesUnstCone`, `BasesTameFive` (audit-16), `WqoGapDer`, `OpsLiftStat`, `OpsLiftGap` (audit-17), `PlainMain`, `PlainMainTrees`, `MainCoitCompare`, `MainStageMeasure`, `MainStage2c` (audit-18), `PlainArith`, `MainTrack`, `MainTrackTests`, `MainCoitPartExamples` (audit-19), `MainTrackOrd`, `MainTrackOrdForms`, `MainCoitTwoSum`, `MainCoitTwoLong`, `MainCoitTwoExamples` (audit-20), `WqoLow` (one-relation). Audit-13 names no comment in a module. The wording for audits 16 to 20 is mine. Later audits are not in it.
`check` writes nothing: each old text occurs once and inside a comment, no two overlap, the file without comments stays the same letter for letter, and none of the files has uncommitted changes. Now: 0 objections. `apply` does the same checks first and writes only if all are passed. Afterwards 263 modules have to be built (`modules` prints the 48; `affected.py` counts).
