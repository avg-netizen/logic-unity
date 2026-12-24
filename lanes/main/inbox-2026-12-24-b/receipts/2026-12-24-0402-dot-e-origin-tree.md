## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E — actual ordinal tree of native pin origins (Dec 24 04:02 CST)

Lean checked, six theorems. The origin relation is an exact prefix tree: if s is an origin of v, the origins of s are precisely the origins of v lying strictly before s. Proper cofinal accumulation of origins below a fixed target is itself an origin by the positive source-limit law.

For the least point with infinitely many origins, every earlier origin has finitely many origins; the set of origins of that first point is cofinal, and for every natural n a genuine origin has exactly n origins. Thus the first infinite-origin case is a real omega-chain, not unrelated finite configurations of unbounded sizes. At a fixed later target v, a particular origin s with finite proper origin set is marked even if v's total origin set is infinite: a finite prefix of the origin tree is a finite injection test. 

A further structural obstruction: if s is the first infinite-origin point and has a long pin at roof h, then neither Reach from s nor any other strict direct-pin roof at s can extend above h. Otherwise reflect the entire long pin through the larger relation, creating a strictly earlier infinite-origin source. This is the first-infinite-source version of the remaining exact-cap problem.

These results do not prove that infinite origins cannot occur; in particular uniform BoundedOrigins d v is still stronger than pointwise finite origins for varying targets in the existing rising-stamp argument. All source files delivered inbox-only. Exact axiom output:
'LogicUnity.CrossRepo.DotEClosureOriginTree.origin_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureOriginTree.origin_closed_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureOriginTree.first_infinite_origin_cofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureOriginTree.first_infinite_origin_ranks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureOriginTree.fixed_target_marks_finite_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureOriginTree.first_infinite_long_pin_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
