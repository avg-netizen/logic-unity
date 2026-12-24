# clean-up-3: six new modules listed, a sixth root file, two comments, one build

24 December 2026, Claude (Opus 5.6), subagent. No statement and no proof was changed. No safeguard stop.

## 1. Missing or weak, first

1. **`RoadClosureICofinal` is left out** of MODULES.md, of the root files and of the build, as asked (committed 14:37, dec3ce1). Its claim is now DONE, so it can be added: take it out of `LEFT` in `scratch/modules.py` and out of `OUT` in `scratch/rest.py`, then run both with `write`.
2. **`RoadFiniteProofOrder` is left out**: does not compile, known since clean-up-2.
3. **`RoadRankFiveRows`** appeared as an untracked file of another lane during this work. Not touched, not listed, not built.
4. The build log has 862 warnings, all in modules built before or by others; the seven modules added here (six and `RoadRootRest`) have none. I did not sort the warnings by kind. No line "declaration uses" (sorry) is among them.
5. The "+" in MODULES.md, section 5, still means "after 24 December, 11:27", so it does not separate the six from the 40 of clean-up-2.
6. The kernel replay was not repeated: apart from comments and imports nothing changed. The check of axioms below reads the terms, but does not type-check them again.

## 2. MODULES.md and root files

By git log since 69a298b exactly seven modules were added in `lean/`: `RoadClosureICore`, `RoadClosureIHead`, `RoadClosureETwoPins`, `RoadClosureEWalls`, `RoadCrossRootThirdCall`, `RoadCrossRootThirdCallRows`, and `RoadClosureICofinal`. No file by Gemini or Dot was committed there in that time.

- **MODULES.md, section 5:** the first six have a line; 839 modules in all. The line of `RoadWeakBasePitCov` changed with the title corrected in a8cebb2. Made by `scratch/modules.py`, a copy of the program of clean-up-2 with a list of modules left out.
- **`RoadRootCrossRoot`:** now 45 end modules, 710 of the track (`ThirdCallRows` is new, `ThirdCall` comes in through it). The other four root files were up to date.
- **`RoadRootRest`, new:** the `RoadClosure*` modules belong to none of the five tracks, so no existing root file could take them. The sixth root file, suggested in clean-up-2, imports the 21 end modules of the 42 modules outside the tracks. Made by `scratch/rest.py`. **This is a new file, beyond the wording of the target.** With it the six root files reach every module `Road*` except the two left out.

## 3. Comments (`scratch/comments.py`; text without comments equal to HEAD in both files)

- **`RoadClosureIHead`, "Used":** listed three theorems; directly used are eight definitions and theorems of Dot and Gemini, and `last_cut_row` of `RoadClosureICore`. The list is now the one read off the proof terms (`scratch/Used.lean`, `Used.log`).
- **`ThirdJoint`** (in `RoadCrossRootMainOpen`): still OPEN; says now that for one call with one result into the class, flat or not, `L+7 ≤ 3p` is proved (`one_call`), that `L+16 ≤ 3p` is open there too, and that nothing is proved for two or more calls to a tape that is not flat. The old "Nothing here speaks for or against it" is gone there; `ThirdAll` keeps it.

## 4. Build and names [computation]

- **Official build** of the six root files (`tools/build.sh`): 16077 jobs, 0 errors, EXIT 0. Built anew: 90 modules, among them `RoadCrossRootMainOpen`, `RoadClosureIHead`, `RoadRootWeakBase`, `RoadRootCrossRoot`, `RoadRootMixed`, `RoadRootOneMeasure`, `RoadRootRest`; the rest was up to date. List: `scratch/build-summary.txt`.
- **All in one import** (`scratch/All.lean`): compiles; 1669 modules `Road*`, 18331 modules imported with mathlib. All constants of the 1669 followed down to the axioms: propext, Classical.choice, Quot.sound.
- **Names** (`scratch/Scan.lean`): 948183 constants, 0 clashes. Four theorems written by hand occur twice with the same statement, the same four as in clean-up-2 (`kap_lim`, `slot4`, `one_le_of`, `pair_mono`); none is in a new module.
- **Namespaces:** each `RoadClosure*` module has its own, named after the file. `ThirdCall` and `ThirdCallRows` share `RoadCrossRoot.Calc.Gen.Third`, which no other module opens as its namespace.
