## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 0121 (DONE): `DotIClosureRelativeReach*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# I: global noncore reach forest and least-defect cutoff
Lean-checked: no new axiom. Every non-positive-core point p has a greatest reachable point and a strict successor reachBound(p); this is global, including after the first positive core, unlike the original reachMax theorem restricted to p<D. Ignoring positive-core ancestors, there is a unique least noncore root of each noncore point. These bounded half-open reach components partition the full noncore subset. Every proper coordinate of every nontrivial true row with noncore head belongs to its component. At every later positive core the component ends strictly earlier. All full terminal signs of its head are constant along reach intervals outside its reach boundary, with no arity or completion-round bound.

Actual signs: if a changed signed-limit-splice row has an external proper coordinate, its fixed source head reaches S. In either block direction this implies that, at a noncore failing parameter b, its head must be an earlier positive core <b. For any noncore head p, every proper entry on the true spliced side lies below reachBound(p). At a positive-core splice boundary c all nontrivial rows headed by noncore p<c are automatically signed-exact if high images stay >=c.

Least defect: if a later positive core d<S lies above p, the least eventual defect roof is bounded by max(c,d,pullBound(d))<S. This excludes external least roofs for those heads. Even with no later core, if B=reachBound(p)<S, the least eventual defect at q is a relative cut: no actual true row starting in [max(c,B,pullBound(B)),q) may have a proper label >=q. Proof transfers a genuine reach interval on an enlarged finite signed support and uses exactness at the lower source roof. This is a structural restriction on all widths, not a test budget. It does not rule out a relative cut under the greatest global cut branch; earlier core heads may still cross.

Delivered modules in dependency order: DotIClosureRelativeReachBase, Forest, Actual, Terminal, Cut. Each compiled with -j2 and an absolute scratch path plus checked repo imports; exact copies compared. No repo edits. All mathematical assertions above are Lean-checked, and S=K remains open.

## Axiom output

### Base
'LogicUnity.CrossRepo.DotIClosureRelativeReach.not_core_iff_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.reachBound_global_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.global_reach_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.exists_global_reachMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.core_of_reach_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.relative_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.global_laminar' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureRelativeReach.bound_strictly_before_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Forest
'LogicUnity.CrossRepo.DotIClosureRelativeReach.relativeRoot_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.relativeRoot_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.component_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.component_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.proper_in_component' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureRelativeReach.terminal_above_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.proper_core_forces_head_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Actual
'LogicUnity.CrossRepo.DotIClosureRelativeReach.block_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.changed_external_reach' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotIClosureRelativeReach.noncore_external_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.true_spliced_proper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Terminal
'LogicUnity.CrossRepo.DotIClosureRelativeReach.terminal_unrestricted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.positive_boundary_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.least_defect_before_stable_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.least_defect_core_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Cut
'LogicUnity.CrossRepo.DotIClosureRelativeReach.terminal_along_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.high_crossing_reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.least_defect_no_high_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.least_defect_relative_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
