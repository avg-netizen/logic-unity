## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E handoff: Residual B removed from the complete native sweep and its outer ProtectedThroughAct seal

Verified in Lean with the CURRENT local repo imports (the handoff native source was not available as a library olean, and contained incomplete changes; this inbox clone corrects those without editing the repo). DotEClosureSubcapSweep has strictly weaker SubcapNativePiece: only native pins with roof h<c have to be immediate, even at the component root. All the transfinite sweep, arbitrary unions, extension through pieces/gaps, native single-pin argument, and high post-pivot reduction pass with this weaker hypothesis.

The actual base exclusion includes the farther native base pin p_base (b_pin<r<a<p_base≤c), transports Reach d p_base, and therefore has STRICT f b_pin < f p_base ≤ c' in each covered component. For horizon fixThrough, reflect the entire packet, including the earlier source and farther reachable point, into the swept prefix, rather than applying an over-strong arbitrary-pin immediacy lemma. If the reflected base is a GlobalGap its base pin is impossible; if in a piece, the farther endpoint bounds strictly the long pin's roof. This removes even exact-cap immediacy at the component root, not just at s>p.

The outer ProtectedThroughAct seal is also checked: combine exclusion before j with the strict packet exclusion of every point in the entire prefix, directly deriving ActiveLevel and the outer closure. Unlike the handoff, this theorem does NOT purport to return full NativeCofinalCover from the strict prefix. The remaining maximal-family consumer should use a pointwise no-packet cover (or an equivalent genuinely weak invariant) rather than require arbitrary exact-cap pins. This is the next integration step. Residual A (marked motion above a pivot at the successor of a PrefixLevel roof) is still open. No claim of S_E=C_E.
 
Absolute-file -j2 build with present repo plus scratch olean overlay; source copied and compared. Standard axioms only. No repository edits.
 
## Axiom output
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.DirectPin.reach_of_covBy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.NativeCofinalCover.exclude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.NativeCofinalCover.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_covered_base_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_spine_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_guard_tail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_cofinal_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_no_long_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_single_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.prefix_excludes_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_horizon_fixThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_horizon_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_horizon_no_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_pin_target_mark' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_pivot_finite_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_high_to_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_pin_roof_le_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_inside_pocket_high_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_high_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_no_high_pivot_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.native_high_postpivot_reduces_to_anchor_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosureSubcapSweep.protectedThroughAct_outer_of_native_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
