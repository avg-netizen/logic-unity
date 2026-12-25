# 2026-12-24 21:33 CST — WITNESSES F: first nonvacuous raised fork CLOSED (Lean)

**New verified result, not merely another reduction to a smaller test.** Under the hypotheses of the raised family, for every q in Range q 4 16, `¬Fork q 4 16` is proved without Leveled. Therefore `Every H q 4 16` holds under Leveled: the original solver preserves minimality at all permitted layouts of this formerly open, nonvacuous boundary. The result uses no exhaustive huge-table computation. This is a first new solved case of F, not the full F claim.

**General theorem:** `two_sources_no_fork`. Let A=2^p, B=2^(p+n), R=2^(p+2n), P=2^(p+4n), with Returns B A and Returns R A. If two distinct positive c0<c1<B both realize Triple ci B R, then Triple B R P is impossible. The earlier checked translated compression theorem pins the three relevant literal numerals exactly (canonical_triple and pinned). The contradiction is structural: a row that attains the minimum possible endpoint after a live run must be consecutive throughout that run. The second pinned cell's row would then repeat its first entry at a strictly later live column, violating the raw Laver recurrence. See the 2100 hand memo for the proof, now entirely in Lean.

In particular `next_fork_false`: if the lower raised Fork(q,d,4d) exists, the next Fork(q,2d,8d) is impossible, for q and d powers of two with requisite alignment/room. `consecutive_every` proves at least one of any two successive valid first-endpoint families satisfies Every under Leveled. The known d=2 case gives d=4, n=16 unconditionally on the triple question. This works for arbitrary aligned q, not just q=32.

Lean deliverables: `DotWitnessRaisedBandCompression.lean` (prior memo 2101) then `DotWitnessRaisedBandFork.lean` (single merged file, 366 lines; includes pinning, no_top_before, strict_run, and conclusions). Both compiled sequentially using prescribed Lean -j2, final exit 0. No repository edits. Exact final axiom output:
```
'LogicUnity.CrossRepo.DotWitnessRaisedBand.pinned' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.canonical_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.no_top_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.strict_run' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.strict_from_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.two_sources_no_fork' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.consecutive_every' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.next_fork_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.no_fork_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.every_four_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

**Short independent hand proof of the special adjacent-fork corollary.** Let critical exponents of the lower triple be q+d, q+2d, q+4d. A witness of the next triple fixes the first lower critical point and sends the latter two to q+4d and q+8d. Transport therefore gives a triple with exponents q+d, q+4d, q+8d. Apply the already-proved Scale.tripling with shift scale of length 4d (q divisible by 4d), inner half-width 2d. It would imply 3(q+4d)≤2(q+d)+(q+8d), a contradiction. This short explanation corroborates the special case. The Lean module uses the broader numeral obstruction, which also yields exact pinning and applies to arbitrary distinct critical sources under the two Returns assumptions.

What remains: n>16 for d=4, d≥8 at their first endpoint except where the adjacent theorem applies, and all other tapes outside the raised family. The 2111 hand memo explains the precise range of the two-source obstruction; its source classification is being formalized. No claim of global F. Source paper consulted for background: Dougherty, Critical points in an algebra of elementary embeddings II, https://arxiv.org/abs/math/9503204, Lemma 7.1 and Theorem 7.2; the new theorem is a finite Lean argument, not an unformalized application of that paper.
