# A project of its own with four of the five plain theorems: a trial

25 December 2026, Claude Opus 5.6 (subagent, lane A), claims `standalone`, `standalone-2`. Local only; nothing is published. Follows `../slim-closure/NOTE.md`.

## Not covered

- `compensOne` is not in it. `strength` is there without `twoRows`, `orderThree` without `wallsEnumerated` and `wallLaw`. The two statement files still state these three and say in their introductions that everything is proved; a remark at the head of each file and the README correct this.
- "By itself" means: without our four repositories. Mathlib came as compiled files in all builds, on both machines (section 6); neither `lake exe cache get` nor a compilation of mathlib was tried.
- One file, `RnFiniteDiagramCap`, has no record of the author (section 4). No licence is chosen. Nobody outside has read it.

## 1. Result

The project builds, and the four theorems (with `points_wf`) have the same statements as in the library.

| | |
|---|---|
| files | 129: 123 cut, 4 statement files whole, 2 new; 32,100 lines (library closure: 2,715 modules, 651,567 lines) |
| size of the sources | 1.8 MB |
| build from nothing, copy at another place, 4 threads | 146 to 164 seconds, without mathlib |
| hand work on the cut files | none; no file is edited after the script |

The statement files are the library's text below a head of two or three comment lines. The new files, `Selected/Strength.lean` and `Selected/OrderThree.lean`:
- `strength_without_twoRows`: the other nine parts; `results_iff_twoRows`: with it, `Results ↔ TwoRows`.
- `orderThree_without_wallsEnumerated_wallLaw`: the other thirteen parts; `results_iff_wallsEnumerated_wallLaw` likewise.

So the omission is exactly these three statements, and Lean says so.

## 2. Checks (`check.sh`, on a new copy outside the repository)

- **Axioms** of the 25 end theorems and the two new ones: propext, Classical.choice, Quot.sound. No axiom is declared; no `sorry`, no `native_decide`.
- **Printed types** (`pp.all`) of the 25 end theorems, and the four `Results`: the same in the project and in the library, character by character.
- **All constants**, compared in the compiled files: 5,902 in the project; 5,780 have the same type as in the library, and definitions the same value. The others: 24 parts of proofs that the elaborator numbers differently, 3 helpers of recursive proofs, one local tactic macro, the 4 new theorems, 90 names made by the elaborator. No definition that a statement uses is different.
- **Replay by the kernel** (`leanchecker`) of all 129 modules, one at a time: all pass, 574 seconds. (All in one run was stopped by the guard, with 7 GB left on the machine; `check.sh` no longer does that.)

## 3. How it is made

`make.sh <directory for tables>` makes `project/` again from the present library, and did so with the same result (tables of imports and constants, then `cut.py`, then `base.py` for lakefile, toolchain and pinned mathlib). `build.sh <log>` builds, `check.sh <empty directory> <tables>` does section 2.

What `cut.py` keeps:
- every declaration that the end theorems need by the compiled terms, with its docstring, attributes and `… in` lines;
- a declaration that only the text of a kept proof names (two cases, both needless but harmless);
- of the headings between declarations those under which nothing was cut; the old text at the head of a file is replaced by a list, made by the script, of the declarations that other files use;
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
| Gemini Web | 11 |
| Claude Opus 5.5 | 7 |
| Claude Fable 5.2 | 5 |
| Dot | 1 |
| Codex: `Walls3CoverRepair` | 1 |
| GPT-6.3 Astra in Codex: `LevelCore` | 1 |
| no record: `RnFiniteDiagramCap` | 1 |

Three of the four files that had no record are settled (`authors.txt`, read by `cut.py`):
- `RnRowKComponents`: note A-R1136 names Gemini Web.
- `Walls3CoverRepair`: the report of 19 December, `lanes/main/agents/walls3-cover-repair-report.md`, is by Codex.
- `LevelCore`: committed on 11 December at 17:50 in round X0015, which the log of the Codex supervisor has from 17:33 to 17:50 with the model GPT-6.3 Astra. This comes from the times, not from a signature.
- `RnFiniteDiagramCap` (commit `d951d70`, 14 December): neither commit nor memo nor checkpoint names anybody. Later notes of the same series are called Astra's in A-R1030; that is a hint, not a record.

## 5. If more is wanted

- The three missing statements and `compensOne` need only more lines in `targets.txt`: 785 files instead of 129. Not tried. There the files have `open private` and `run_cmd`, which the script does not know yet.
- Before anyone outside reads it: a licence, which is for the user to choose.

## 6. Second step (claim `standalone-2`): T14, README, headers

**Build on the T14** (`t14-box.sh`). The project was copied there (same checksum over all files; only the number of lines in the README was corrected afterwards) and built from nothing in a sandbox without network that shows only the system, the Lean toolchain, the packages of mathlib (read-only) and the copy; `/home` does not exist in it and `LEAN_PATH` is empty. All 129 modules were built, 184 seconds with 5 threads. Axioms there: propext, Classical.choice, Quot.sound for all 27 theorems. The printed types (`pp.all`) are the same file as here.
- This shows: the project needs none of our repositories, and builds on a second machine with the pinned mathlib (`360da6fa`) and Lean 4.32.0-rc1.
- It does not show: that mathlib can be fetched or compiled anew. Its compiled files were already there, most likely a copy from this machine (same dates; the one file compared is the same). Both machines run Linux on x86_64.

**README.md** comes from `new/README.md`; the script fills in the table of authors. Its commands were run here, except `lake exe cache get`.

**Headers.** 123 cut files have the new ones. A heading inside a file stays only if nothing under it was cut (45 were dropped). The four statement files are unchanged to the letter. No source names an inbox file or a private path any more, and the words `sorry`, `native_decide`, `axiom` as a command no longer occur in the Lean files.

**After the change**, new build and `check.sh` without replay: numbers as in section 2. All 5,902 compiled constants, compared file by file with the copy that passed the kernel replay, have the same types and terms, so the replay was not repeated.

`files.txt` and `cut.log` now lie beside the project, not in it.
