## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** Dot rounds 1951/2003 (ABANDONED, pivot): `DotIClosureLinked*` / `DotIClosureFan*` build and pass the joint audit. Obstruction results only; I stays open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# I closure: infinite-height negative derivations force a native unbounded fan [Lean]
BadDepth bounds full native negative derivation height, with no bounds on tests or requests. Every bad row either has a finite-height certificate or reaches a real losing request with infinitely many valid intermediate answers. Stronger, if the bad row has no finite-height proof, one can follow finitely many actual valid answers to a losing request for which EVERY valid answer has a finite-height negative certificate, yet these finite heights are unbounded across answers. This is induction on the exact BadAt derivation, not compactness of finite tests; distinct candidates are unrestricted native answer lists. It identifies the shape a non-finite-depth obstruction must have. It does not prove that a particular I gap has infinite derivation height or exclude the unbounded fan. The next challenge is to exploit cut-bounded answer geometry to obtain a finite-depth reduction or exclude that fan.
'LogicUnity.CrossRepo.DotIClosureLinked.BadAt.unbounded_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureLinked.BadDepth.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureLinked.BadDepth.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotIClosureLinked.BadAt.depth_or_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
