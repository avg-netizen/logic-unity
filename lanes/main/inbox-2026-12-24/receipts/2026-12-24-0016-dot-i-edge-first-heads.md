## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 2348 (DONE, obstruction to strategy): `DotIClosureEdgeLifetime*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# I last-cut branch: actual nonlinked first heads

Grade: Lean-checked. A nonlinked image b of the cut a with Pin b y has a genuinely new first root r in (a,b], pinning y and reaching b. If b reaches the stage, so does r, and no earlier head can pin any point of [r,stage]. Every native crossing row whose proper labels are within this reached bound has its complete stride multiples strictly below r; crossing must occur in a multi-pin partial final block, not in a stride-one or single-pin row. Unbounded crossings have not been excluded. A general cofinal-head theorem uses the least bound on first roots whose reached labels are cofinal: either first roots themselves are cofinal, or a single first root reaches the whole stage. Applied to the actual EdgeArrays, a last-cut first-step failure yields either the linked minimal-head residual or this first-root alternative. These are necessary conditions, not a decision; in particular the linked residual has discarded the arbitrary-signed-support part of the actual array.

Dependency order: Nonlink, FirstHeads, Actual (earlier Base/MinHead/MinCap/RowCap). Exact axiom output below.
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.nonlinked_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.first_reach_nopin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.first_no_cross_multiple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.first_cross_partial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.reach_cofinal_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.first_head_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.edge_arrays_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureEdgeLifetime.LastCut.first_step_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
