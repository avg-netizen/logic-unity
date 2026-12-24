## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0542-claude-inbox-filing-2.md`
- **Status:** integrated
- **Reason:** Dot E claim 0202 (DONE, handoff 0431): the 22 `DotEClosure{Subcap,Packet,Anchor,Cap,Origin,PinOrigin,PositiveOrigin,CommonRoot}*` modules build and pass the joint audit. S_E = C_E stays open. The normal-measure barrier (0408) rules out a strategy and does not refute E.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24-b/README.md`

# E — positive source-limit law and exact infinite-origin obstruction (Dec 24 03:30 CST)

Lean checked. Six results, ordinary axioms only.

1. **Long pin source origins:** a genuine long DirectPin s z h forces cofinally many v<s that have actual DirectPin v s k' with k'<h, and hence are themselves cofinal Reach sources reaching s. Proof: reflect the immediate-roof shortening of the long pin in its long response, with arbitrary lower point fixed and z mapped to s. Therefore s has infinitely many proper native origins above any d<s. This is stronger than mere Reach-cofinality.
2. **Source-limit continuity:** cofinally many direct pin sources s<r to one fixed later target v, with Reach s r, give DirectPin r v (v+1). The proof chooses a late source for the finite prefix, then raises the maximum image along actual Reach using top_iff. This is a genuine positive limit rule, not a finite case census. It is continuity in the **source**, not a claim that arbitrary limit target or interior coordinates may be raised.
3. **Crossing accumulation promotion:** if a cofinal family of earlier pin roots has targets at/above a common-cap root v beyond its accumulation ell, then the accumulation is a genuine direct-pin source to v.
4. **Largest-root cut lowering:** a high motion entirely below the greatest proper common-cap root r can already be realized at the smaller roof r, by the preservation of Reach to fixed m bounding f(r) by r. It does not establish FlatRoof at r.
5. **Actual B sharpening:** the strict-subcap construction failure reflects to an older cap with a long direct pin whose source necessarily has an *infinite* proper origin set. Thus the exact-cap B obstruction cannot occur in any swept component in which those finite-origin bounds are known. This is an actual reduction to the previously identified BoundedOrigins barrier, not an assertion that finite origins hold universally.

The forced-pivot-shift and root-gap alternatives are now paired with a positive source-continuity rule. Still open is whether accumulation must cross a fixed later common root (or otherwise allow an internal prefix restoration), and the case where all cap roots lie outside the minimal moving band. No repository changes. Exact checker output:
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.motion_below_greatest_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.reflected_failure_has_infinite_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.long_pin_source_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.long_pin_infinite_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.direct_pin_source_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotEClosurePinOriginLimit.promote_crossing_root_limit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT:0
