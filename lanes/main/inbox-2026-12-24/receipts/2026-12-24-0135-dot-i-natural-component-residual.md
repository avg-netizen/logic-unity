## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot round 0121 (DONE): `DotIClosureRelativeReach*` build and pass the joint audit. I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# Natural component-end repair: actual two-way residual for every noncore first failure
Lean checked, no extra axioms. A finite positive obstruction at B=reachBound(p) proves that every signed b-limit, p<=b, eventually sends B and every larger source point to at least B. Proof composes the genuine finite signed map on an obstruction with a hypothetical local positive copy from an image below B; this contradicts the finite witness. It does not assume that semantic Reach is preserved by the signed map.

Consequently, at a noncore eligible parameter b<S with Covers b S, the end c of its unique maximal noncore reach component is strictly inside S and is admissible for the actual repair test (the high side remains >=c). It is independent of the denied finite support. A uniform changed row at this boundary must have one of exactly two alternatives:
* The source head is a positive core.
* The source head p is noncore in the SAME bounded component as b, all proper entries are strictly below c, and the sole upper entry q is the terminal roof. The actual signed discrepancy is then just Fact(W,q) vs Fact(W,f(q)), with W literally unchanged. Completed earlier bounded components cannot contribute: the boundary guard forces every proper source coordinate of either true side to be below the fixed parameter.
If a later positive core d in [c,S) exists, the terminal-only alternative cannot have an external source roof q>=S. A genuine signed K-copy also puts every original denied support below K while fixing the whole stage prefix (stronger than countability alone).

The natural split is not the earlier special upward/downward split. This is a necessary residual for any actual denied step at noncore b, not yet sufficient for failure and not a proof of S=K. The two remaining mechanisms are positive-core-headed rows and a whole bounded component's terminal signatures. No further local edge/width case sweeps in this round.

Delivered in dependency order: DotIClosureRelativeReachGuard, NaturalSplit, Residual, after Base, Forest, Actual, Terminal, Cut. All checked -j2 on absolute scratch paths against repo imports and overlay, exact source copied and compared. No repo edits.
 
## Axiom output

### Guard
'LogicUnity.CrossRepo.DotIClosureRelativeReach.boundary_event_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.boundary_all_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.component_internal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.component_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### NaturalSplit
'LogicUnity.CrossRepo.DotIClosureRelativeReach.finished_component_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.uniform_at_high_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.component_terminal_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

### Residual
'LogicUnity.CrossRepo.DotIClosureRelativeReach.actual_component_alternative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.terminal_component_external_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotIClosureRelativeReach.denied_below_signed_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
