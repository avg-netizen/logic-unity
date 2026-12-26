# A project of its own with four of the five plain theorems: a trial

25 December 2026, Claude Opus 5.6 (subagent, lane A), claims `standalone`, `standalone-2`, `standalone-3`. Local only; nothing is published. Follows `../slim-closure/NOTE.md`.

## Not covered

In the small project (for the complete one see section 7):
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

- The three missing statements and `compensOne`: done as a second project, section 7.
- Before anyone outside reads it: a licence, which is for the user to choose.

## 6. Second step (claim `standalone-2`): T14, README, headers

**Build on the T14** (`t14-box.sh`). The project was copied there (same checksum over all files; only the number of lines in the README was corrected afterwards) and built from nothing in a sandbox without network that shows only the system, the Lean toolchain, the packages of mathlib (read-only) and the copy; `/home` does not exist in it and `LEAN_PATH` is empty. All 129 modules were built, 184 seconds with 5 threads. Axioms there: propext, Classical.choice, Quot.sound for all 27 theorems. The printed types (`pp.all`) are the same file as here.
- This shows: the project needs none of our repositories, and builds on a second machine with the pinned mathlib (`360da6fa`) and Lean 4.32.0-rc1.
- It does not show: that mathlib can be fetched or compiled anew. Its compiled files were already there, most likely a copy from this machine (same dates; the one file compared is the same). Both machines run Linux on x86_64.

**README.md** comes from `new/README.md`; the script fills in the table of authors. Its commands were run here, except `lake exe cache get`.

**Headers.** 123 cut files have the new ones. A heading inside a file stays only if nothing under it was cut (45 were dropped). The four statement files are unchanged to the letter. No source names an inbox file or a private path any more, and the words `sorry`, `native_decide`, `axiom` as a command no longer occur in the Lean files.

**After the change**, new build and `check.sh` without replay: numbers as in section 2. All 5,902 compiled constants, compared file by file with the copy that passed the kernel replay, have the same types and terms, so the replay was not repeated.

`files.txt` and `cut.log` now lie beside the project, not in it.

## 7. The complete version, `full/project` (claim `standalone-3`)

All five theorems with every part, and `points_wf`. The small project stays as it was (only a line in its README) and is the one to show first.

| | |
|---|---|
| files | 793: 788 cut, 5 statement files whole, none new; 165,000 lines, 7.8 MB |
| build from nothing on the T14, in the sandbox of section 6 | 664 seconds with 5 threads, without mathlib |
| hand work on the cut files | none |

**Checks.** The main machine was busy (the guard stopped a build there), so the final version was built on the T14 and its compiled files were compared with the library here. The version before it (without rule 4 below) was built here in 659 seconds with 4 threads.
- **Axioms** of the five theorems and `points_wf`: propext, Classical.choice, Quot.sound. No `sorry`, `native_decide` or declared axiom in the sources.
- **Printed types** of the six and the five `Results`: the same as in the library.
- **All constants:** 22,892 in the project; 22,726 have the same type, and definitions the same value. The others: 35 parts of proofs, in 10 theorems, that the elaborator numbers differently, 131 made by the elaborator. No definition differs.
- **Replay by the kernel**, one module at a time, on the T14: all 793 pass, 3,899 seconds (`t14-replay.sh`).

**Rules added to `cut.py`** (the small project comes out the same with them):
1. `open private … from` a module of mathlib is kept as it stands; `run_cmd` needed nothing.
2. A file may end without `end`; the script then writes the missing name.
3. `rule simp-rfl` in `extra.txt`, for this project only: `@[simp]` lemmas proved by `rfl` leave no trace in the terms, so they are kept if they speak only of kept things (22 lemmas; two were needed).
4. In a `variable` line the universe in `Type u` was taken for a name that is gone, and the line was dropped. The project still compiled, but six definitions of `HeightWilkenTrace` had other universes than in the library. The comparison of the constants showed it; now they are the same.

No file was edited by hand. The first build stopped at three files (rules 2 and 3), the second went through.

**Authors.** For a file without a producer line or co-author line the script now takes the first note that presents the file, if it names an author below its title and is dated within a day of the commit. 118 files stay without a record: 103 of this repository, 15 of `logic-lineages-papers`.

**Can the cost be lowered cheaply? No; left as it is.** Counted by the terms (all five: 790 modules, 130,322 lines):

| without the proof of | modules | lines |
|---|---|---|
| Γ₀ < Θ (`gamma_below`) | 790 | 130,322 |
| Γ₀ < `nativeChainIndex 1`, from which κ(Γ₀) = Γ₀ and the explicit law below Γ₀ follow | 717 | 117,373 |
| `test_computable` | 757 | 124,324 |
| all three | 684 | 110,341 |

- Γ₀ < Θ alone saves nothing: the other parts need the same modules anyway. It is what makes `wallsEnumerated` by itself expensive, as `slim-closure` says, but not the whole.
- κ(i) = i for epsilon numbers i ≤ Γ₀ could perhaps be derived from the law itself by induction on i. I did not try it. It would save 73 modules, but it needs a second proof of `wallLaw`, since existing modules are not changed.
- `test_computable` enters through three theorems whose statements say `Computable`, and 486 constants in 112 modules lie above it. A classical version would have to go through that chain.
