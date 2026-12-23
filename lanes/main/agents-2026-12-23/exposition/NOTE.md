# An account of the recursive class and the joint class, and one small module

23 December 2026, Claude (Opus 5.6). Claim `2026-12-23-0420-claude-opus56-exposition`. **CROSS-ROOT itself stays open.**

## Module `RoadCrossRootUniqFar` [Lean], commit 1cb9dd2
- `short_not_class`: a tape of rank `ε_f`, `f < ω^ω`, with fewer rows than `stem ++ tapeS (.low f)` is not in the recursive class.
- `half_not_class`: for `m > 0` a valid stable tape of rank `ε_(2m)` with `2m+7` rows outside the class. `seed_not_class`: `RankWidth.seed` is outside it.
- `least_reached`: for `Jumps T F`, `Nf t`, `val t < powerLimit`, every `family T n` reaches `stem ++ pTape t`; so the bound of `family_least` is attained.

Official build 6289 jobs, EXIT 0 (`scratch/build-summary.log`); 4 theorems audited, only propext, Classical.choice, Quot.sound (`scratch/FarAxioms.log`).

## Text `lanes/main/cross-root/EXPOSITION.md`
State described: the results up to commit b055398, and `UniqFar`. All 40 theorems of `RoadCrossRootMain` are stated and cited. Every cited name is declared (checked by a script; `coreBound` is in the vendored `Alexander313`).
The statements about ranks of the class without a Lean name (no rank from `ε_(ε₀)` on below C; `ε_(ω^ω)` is one, `ε_(ω^ω+1)` is not) are proved from `class_ranks` in `scratch/Gap5.lean`, which is not in the library.
Sentences to check first: `UNSURE.md`.

Examples: `scratch/ex1.txt`, `ex3.txt` (questions) and `ex1.log`, `ex3.log` (answers) were run with `scratch/HeadTool.lean`, the tool as committed in c93b0c8 in one file, because `tape.sh` in the working tree was being changed. All full tapes in
the code blocks were compared with these logs by a script. The numbers of rows for C·ω, C·C, C^ω are from `scratch/Ex4.lean` (`Ex4.log`), the ε-tapes from `Ex2.lean`.

New observation [computation]: the tool finds the 5-row tape of rank `ε₀` and the 9-row tape of rank `ε_2` in `OrdZ`. So tapes of the joint class can be shorter than the shortest tape of the recursive class with the same rank.

## Not covered
Results committed while this was written (`OrdP`, the tables of `treeB`) and the lanes still running are not in the text. No Lean statement here for the new observation (since then `seed_joint`, `eps_joint` in `RoadCrossRootUniqBack`). The text has about 4400 words with the examples, more than the 6 pages asked for.
