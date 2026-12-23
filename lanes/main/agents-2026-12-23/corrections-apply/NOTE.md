# The collected comment corrections are in the modules

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-corrections-apply`. Commit 5792576: 85 places in 49 modules `RoadCrossRoot*`, comments and docstrings only.

## 1. What was changed
The table with old and new text is [`recheck/scratch/corrections.md`](../recheck/scratch/corrections.md). 84 changes were collected from audits 6 to 22, plain-classes, plain-written, one-relation and stage-3-names. One is new: the comment of `PlainMain.CompareKnown` said "With a function f that names the ranks as above, there is …", which can be read as "for every f"; it now says "There is a function f …, and with it …", as in the statement.
The three places of audit 21 were in the modules already (7084233); of two older ones for `PlainArith` one was applied before and one was no longer needed (`definitions-6/NOTE.md`). No module had to be left out: none of the 49 was changed by a running lane or had uncommitted changes.

## 2. That nothing else changed
- Each of the 49 files is the file of the commit before plus the listed replacements, exactly.
- Without comments the files are the same as before, letter for letter: checked by `corrections.py` and by a second program that finds the comments in another way (`recheck/scratch/strip.py`).
- Official build of the 330 modules that are or import one of the 49: no error, peak 4.6 GB. No module had to be restored.

## 3. The kernel
`recheck/scratch/again.sh six five 1` at commit 5792576 (`recheck/scratch/round-six/summary.txt`, `replay.log`):
- 772 modules of the family, all built; for 4992 project modules under them the hash of the committed source and of the compiled file is the one in the trace of the build, 0 differences.
- 124 compiled files are new or different since round five (3abdefe): the 49 changed ones and 75 that came or changed since. `leanchecker`, one module at a time: 124 passed, 0 failed. The other modules that were built again have the same compiled files as before, byte for byte; round five and earlier rounds cover them.
- **A gap in `again.sh`, closed by hand**: a module with an unchanged compiled file is not replayed again when the statement of something it imports has changed. `scratch/dependents.py` in `recheck` finds these modules: `PlainArithProof`, `PlainArithNames`, `PlainArithTerm`, `PlainArithCover` (after 7084233), and six `Wqo…` modules that the replay of the whole project at 180db11 had covered already. All ten were replayed: passed (`round-six/replay-dependents.log`). The next round needs this step too.
- Axioms: only propext, Classical.choice, Quot.sound; no opaque constant of the project under a theorem.
- No name clash any more (`one_repr` was the only one).
Not covered: a check with a second, independent kernel; modules that were committed after 5792576.

## 4. The map of the library
`cross-root/MODULES.md` was made again (825 modules at b936995; 626 lie under a main result, 57 more only under the collections, 142 under neither). New: lines for all modules since e3f4502; letters J, N, B for `jointResults`, `countResults`, `baseResults` and F for `benchmark` (the completion test). The rows CROSS-ROOT, 2c and 3 of ROADMAP.md are short since 14:12, their long form stands in `cross-root/STATE.md` and `stage-3/STATE.md`; the program now reads both, otherwise eight modules that carry named results would have looked unused.
