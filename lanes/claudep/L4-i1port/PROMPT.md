Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: measure, and if small port, the cone of Unity's general I-1 reductions into Lineages

You are in `projects/inverse/logic-lineages`, branch `work/unity-transfers-20261212`. logic-unity is at `/home/other/storage/projects/palace2/projects/logic-unity`, branch `work/i1-recovery-20261212`.

Earlier sessions ported Unity theorems into `lean/Proofs/Dec12/` (see `logic-unity/lanes/claudep/L-iv6port/REPORT.md` and `L2-cones/REPORT.md` for the method and scripts: `nscone.py` / `nscone2.py` for a source-level estimate, `ConeLineages.lean` / `ConeL2.lean` for the exact constant traversal on a ported copy; a finished port looks like `lean/Proofs/Dec12/IV6/` plus `IV6Closure.lean`). Do the same for the reductions of the general form of problem I-1 (every valid literal basic Laver pattern has a rank), all under `logic-unity/lean/LogicUnity/CrossRepo/`:

- `RawPointerAccessible.lean`: `pointer_words_accessible`, `general_i1_iff_noRecurringM`
- `RawTransientClosure.lean`: `general_i1_iff_transientClosure`, `failure_has_transient_frontier`
- `RawRelativeClosure.lean`: `relative_ranked`, `ranked_of_under`, `frontier_under`

Statements and context: `logic-unity/tracks/A-reflection-algebra/notes/A-R722.md` and `A-R790.md`.

1. Estimate the cone at source level. The definitions (`Pat`, `rawStep`, `Valid`, `Stable`, `Ranked`, `general_i1`) live in Unity's `TrackA` and `Lanes` modules, so expect them in the cone, unlike the earlier ports. Report the module list and line count.
2. If the cone has at most 45 Unity modules, port it (copies with only import lines and the root namespace prefix changed as the earlier ports did, unused imports dropped, provenance header) into `lean/Proofs/Dec12/I1/`, add `lean/Proofs/Dec12/I1Reductions.lean` restating the seven theorems with `#print axioms`, and build with `cd lean && lake build Proofs.Dec12.I1Reductions`. Unity's compiled files may exist on this machine now (`logic-unity/lean/.lake/build`), but build the port inside Lineages only; do not build Unity.
3. If the cone exceeds 45 modules, do not port. Report the list and the smallest sub-target (for example `pointer_words_accessible` alone) whose cone fits.
4. In either case draft, in your report only, a Lineages note `notes/original-problems-2026-12-12/I1-GENERAL-REDUCTIONS-UNITY.md` in the style of `IV6-LEVEL-CLOSURE-UNITY.md` in that directory: what is proved, what is not (no rank of Qi's p_BO, general I-1 open), exact statements.

Stop rule: stop when the port is built or reported too large. Do not edit notes or status files. You may write only in `lean/Proofs/Dec12/I1/`, `lean/Proofs/Dec12/I1Reductions.lean`, and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/L4-i1port/` (REPORT.md there).
