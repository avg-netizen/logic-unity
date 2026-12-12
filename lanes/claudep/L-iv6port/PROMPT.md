Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: make the IV-6 level-closure transfer "Lean in Lineages" by a minimal port

You are in the logic-lineages repository (`projects/inverse/logic-lineages`), on the local branch `work/unity-transfers-20261212`. Its Lean package is `lean/` (Lean v4.32.0-rc1, same Mathlib pin as Unity). The sibling repository logic-unity is at `/home/other/storage/projects/palace2/projects/logic-unity` (Lean package in its `lean/`, which depends on this one; never the reverse).

Read only: `notes/original-problems-2026-12-12/IV6-LEVEL-CLOSURE-UNITY.md` and `III25-DJ-SUPPLIER.md` (what a finished port looks like), `lean/Proofs/Dec12/DJSupplier.lean`, one file of `lean/Proofs/Dec12/Seed/` (the provenance header format), and `lean/Proofs/N61/IV6LimitClosure.lean` (the conditional theorems whose hypothesis `hClosed` is to be discharged).

The Unity theorems to bring over are in `logic-unity/lean/LogicUnity/CrossRepo/CapClosure.lean`:
`iv6_level_limit_closed` and `iv6_all_levels_eq_unbounded`. Their module-import closure is 273 Unity modules, too large to copy. Most of that is import noise.

Steps:
1. Measure the true dependency cone. In `logic-unity/lean`, write a small Lean file under `logic-unity/lanes/claudep/L-iv6port/` that imports `LogicUnity.CrossRepo.CapClosure` and, by traversing the constants used transitively by those two theorems (as `#print axioms` does, via `Lean.Environment`/`ConstantInfo`), prints the set of `LogicUnity.*` modules that own at least one used constant. Run it with `lake env lean <file>` from `logic-unity/lean` (the modules are already built; do not rebuild them). Write the list and count to your REPORT.
2. If the cone has at most 45 Unity modules: copy exactly those modules to `lean/Proofs/Dec12/IV6/<Name>.lean` here, renaming `import LogicUnity.…` lines to `import Proofs.Dec12.IV6.…` and dropping imports of Unity modules outside the cone (add one back only if the build needs it, and count it). Keep namespaces and proofs unchanged; add the provenance header (Unity file path, `git -C … log -1 --format=%H`, SHA-256 of the source). Then write `lean/Proofs/Dec12/IV6Closure.lean` that restates the two theorems in this repository's namespace and applies `all_levels_eq_unbounded_of_closed`-style results without the `hClosed` hypothesis, with `#print axioms`. Build with `cd lean && lake build Proofs.Dec12.IV6Closure`.
3. If the cone is larger than 45 modules, do not port. Report the list grouped by what each group is for, and the smallest sub-result that would be portable.

Stop rule: stop after the build succeeds (step 2) or after the cone report (step 3). Do not update notes or status files; report what should change in them.

You may write only in: `lean/Proofs/Dec12/IV6/`, `lean/Proofs/Dec12/IV6Closure.lean`, and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/L-iv6port/`. Write your REPORT.md in that last directory.
