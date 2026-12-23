# WITNESSES (R): exact first-cap and subtable tests

Active claim 2026-12-21-1809-dot-witness-reverse. Inbox only.

- **Lean-checked equivalence, not merely a sufficient criterion.** On the locked [0,1,2,4,256,p] face, reverse projection for every minimal completion projecting into that face is equivalent to joint attainment of the minimum third point and the minimum fourth point. If p is the least admitted roof, the entire comparison can be made at cap p+1: every third point smaller than a candidate at p remains visible at p+1 even when its later fourth point is clipped, and any visible triple has an actual finite extension under Leveled. Thus the test does not quantify over unknown later roofs.
- **Literal subtable version.** A row of period 2^k is equivalent to an anchored faithful embedding of the literal 2^k-entry table. If a row attains j as its image at column 2^k, its period at height j+1 is exactly 2^(k+1). In the benchmark a roof row therefore has a 32-label certificate. On a nonidentity doubling lift, the entire first half of the row is retained numerically from the preceding table, not only modulo its size. In particular the early reply label is already recorded in the projected row.
- **A cheaper negative certificate.** Take one admitted roof p and one real triple ending at R with pair 4 → 256. If at cap p every row with the required starter residue and reply ≤ R is already saturated in column 8, none of those rows can realize the roof p in column 16 in any lift. The old-roof test then gives a genuine failure of reverse projection. This suffices without checking all their upper lifts or knowing the least roof. The saturation hypothesis has not been established for any benchmark candidate p, R.

The table at the actual least cap can still be far too large to evaluate. A 32-label embedding is a certificate shape, not a cheap method for finding its labels or ruling out all smaller replies. No numerical minimum or blanket reverse law is claimed.

## Absolute inbox Lean replays

```text
'LogicUnity.CrossRepo.DotWitnessReverseLockedExact.one_cap_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseLockedExact.locked_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.excludes_from_previous_column' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.reverse_counterexample_previous_column' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.doubling_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.period_iff_anchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.period_after_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest.roof_32' depends on axioms: [propext, Classical.choice, Quot.sound]
ABSOLUTE_CHECK_OK
```
