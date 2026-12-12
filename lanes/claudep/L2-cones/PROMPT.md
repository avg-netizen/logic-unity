Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: measure the dependency cones of the remaining IV-6 and II-6 transfer theorems; port the small ones

You are in `projects/inverse/logic-lineages`, branch `work/unity-transfers-20261212`. logic-unity is at `/home/other/storage/projects/palace2/projects/logic-unity`.

An earlier session did exactly this for the IV-6 level-closure theorems. Read its report, `logic-unity/lanes/claudep/L-iv6port/REPORT.md`, and reuse its scripts in that directory (`nscone.py` for a source-level estimate, `ConeLineages.lean` for the exact constant traversal on a ported copy). Its key findings: the Unity modules concerned have no compiled files on this machine, so do not try to import them from Unity and do not build Unity; estimate at source level, port, then run the exact traversal on the ported copy from `logic-lineages/lean`. A finished port looks like `lean/Proofs/Dec12/IV6/` plus `lean/Proofs/Dec12/IV6Closure.lean`.

Targets (statements are quoted in `notes/original-problems-2026-12-12/IV6-LEVEL-CLOSURE-UNITY.md` and `II6-INITIAL-SEGMENT-UNITY.md`):
- Group A, one-row core: `one_row_core`, `one_row_core_type`, `iv6_iff_one_row_core_type`, `one_row_core_strict_subset` in `logic-unity/lean/LogicUnity/CrossRepo/OneRowCore.lean`; `iv6_iff_least_unbounded` in `FirstAdditivePair.lean`.
- Group B, II-6: `signed_core_below_firstIncomingLimit`, `firstIncomingLimit_eq_enumOrd`, `ii6_intersection_omega_lt_coreType` in `LevelCore.lean`; `first_source_iff_finite_levels` in `FiniteLevelExtension.lean`.

For each group: estimate the cone. If it has at most 45 Unity modules beyond those already ported under `lean/Proofs/Dec12/IV6/`, port it (copies with only import lines changed, unused Unity imports dropped, provenance header as in the existing ports) into `lean/Proofs/Dec12/IV6Core/` (group A) or `lean/Proofs/Dec12/II6/` (group B), reusing the already ported modules by import, and add a restatement file `lean/Proofs/Dec12/IV6Core.lean` / `II6Segment.lean` with `#print axioms`. Build with `cd lean && lake build <that module>`. Then run the exact traversal and report the module count. If a group's cone exceeds 45 modules, do not port it; report the list.

Stop rule: stop when both groups are either built or reported as too large. Do not edit notes or status files; say in your report what should change in them.

You may write only in `lean/Proofs/Dec12/IV6Core/`, `lean/Proofs/Dec12/II6/`, the two restatement files, and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/L2-cones/` (REPORT.md there).
