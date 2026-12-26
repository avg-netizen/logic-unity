# A project of its own with four of the five plain theorems: a trial

25 December 2026, Claude Opus 5.6 (subagent, lane A), claim `standalone`. Local only; nothing is published. Follows `../slim-closure/NOTE.md`.

## Not covered

- `compensOne` is not in it. `strength` is there without `twoRows`, `orderThree` without `wallsEnumerated` and `wallLaw`. The two statement files still state these three and say in their old headers that everything is proved; a remark at the head of each file corrects this.
- "By itself" means: without our four repositories. Mathlib and its packages were taken from the compiled copy on this machine; a build on another machine, with mathlib from its cache, was not tried.
- Four files have no record of the author (section 4). There is no licence file and no page for a reader.
- The headers of the cut files are the old ones and describe the whole file; a line in each says so. Two of them name files of our inbox.

## 1. Result

The project builds, and the four theorems (with `points_wf`) have the same statements as in the library.

| | |
|---|---|
| files | 129: 123 cut, 4 statement files whole, 2 new; 33,100 lines (library closure: 2,715 modules, 651,567 lines) |
| size of the sources | 1.8 MB |
| build from nothing, copy at another place, 4 threads | 146 to 164 seconds, without mathlib |
| hand work on the cut files | none; no file is edited after the script |

The statement files are the library's text below a head of two or three comment lines. The new files, `Selected/Strength.lean` and `Selected/OrderThree.lean`:
- `strength_without_twoRows`: the other nine parts; `results_iff_twoRows`: with it, `Results ↔ TwoRows`.
- `orderThree_without_wallsEnumerated_wallLaw`: the other thirteen parts; `results_iff_wallsEnumerated_wallLaw` likewise.

So the omission is exactly these three statements, and Lean says so.

## 2. Checks (`check.sh`, on a new copy outside the repository)

- **Axioms** of the 25 end theorems and the two new ones: propext, Classical.choice, Quot.sound. No axiom is declared; `sorry` and `native_decide` stand only in comments (8 places).
- **Printed types** (`pp.all`) of the 25 end theorems, and the four `Results`: the same in the project and in the library, character by character.
- **All constants**, compared in the compiled files: 5,902 in the project; 5,780 have the same type as in the library, and definitions the same value. The others: 24 parts of proofs that the elaborator numbers differently, 3 helpers of recursive proofs, one local tactic macro, the 4 new theorems, 90 names made by the elaborator. No definition that a statement uses is different.
- **Replay by the kernel** (`leanchecker`) of all 129 modules, one at a time: all pass, 574 seconds. (All in one run was stopped by the guard, with 7 GB left on the machine; `check.sh` no longer does that.)

## 3. How it is made

`make.sh <directory for tables>` makes `project/` again from the present library, and did so with the same result (tables of imports and constants, then `cut.py`, then `base.py` for lakefile, toolchain and pinned mathlib). `build.sh <log>` builds, `check.sh <empty directory> <tables>` does section 2.

What `cut.py` keeps:
- every declaration that the end theorems need by the compiled terms, with its docstring, attributes and `… in` lines;
- a declaration that only the text of a kept proof names (two cases, both needless but harmless);
- `namespace`, `section`, `open`, `variable`, `include`, `notation`, `set_option`, as far as something kept follows them and what they name still exists;
- as imports the modules that are used, and the outside modules that the file had in the library through all its imports.

Module names and names of theorems are unchanged. `targets.txt` has the theorems; for exceptions there are `extra.txt` and `drop.txt`, which were not needed.

**What the script had to learn** (five builds; each fault was a rule for all files, not a repair of one):
1. names in the text also match local names and private lemmas of other files; terms come first now;
2. `import Mathlib` everywhere breaks a file, since more notation is loaded; so the imports are those of the library;
3. in mathlib only a `public import` is passed on;
4. local notations count as declarations in the compiled files and were cut;
5. a `variable` line may name something that is kept elsewhere but not imported here.

## 4. Credits

Each file begins with its origin (repository, module, how many lines are kept) and the author by our notes or, without a note, by the co-author line of the commit:

| Author | files |
|---|---|
| Claude Opus 5.6 | 78, and the 2 new ones |
| logic-lineages (Claude and GPT Sol, by its README) | 22 |
| Gemini Web | 10 |
| Claude Opus 5.5 | 7 |
| Claude Fable 5.2 | 5 |
| Dot | 1 |
| no record: `LevelCore`, `RnFiniteDiagramCap`, `RnRowKComponents`, `Walls3CoverRepair` | 4 |

## 5. If more is wanted

- The three missing statements and `compensOne` need only more lines in `targets.txt`: 785 files instead of 129. Not tried. There the files have `open private` and `run_cmd`, which the script does not know yet.
- Before anyone outside reads it: a page that says what is proved, a licence, shorter headers, and a build on another machine.
