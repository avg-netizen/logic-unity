# Foothills B, eighth round: less reach, no greater rank (18)

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-7.md`.

## Verdict

1. **Proved [Lean], if the greater bounds are all 0 or infinite:** m(i) ≤ m′(i) for all i gives rank(m) ≤ rank(m′), for every word. The smaller bounds m may be anything. Even free choice of the stopping place at each call gives no more rank than the greatest reach. Module `RoadFootReachMono`: `less_reach`, `rank_free`.
2. **Proved [Lean]: only the number of unlimited kinds counts.** Let K kinds have no bound, wherever they lie, and let all other leaves stop at the parent. Then the ranks lie between those of the wholly unlimited system with kinds ≤ K and with kinds ≤ K+1. Module `RoadFootReachCount`: `count`. With Buchholz's ordinals [source]: the ceiling lies between ψ₀(Ω_(K+1)) and ψ₀(Ω_(K+2)).
3. **In a wider setting the "obvious" statement is false.** If a leaf may also pass over points of *smaller* kind, more reach can give less rank. Example in section 3.
4. **Open: positive finite m′,** for example m = 1 against m = 2. No counterexample found.

In both modules termination of the greater system is a hypothesis. It is not proved there (for unlimited reach it is Buchholz's theorem). The modules speak of forests; that the calls are those on words was checked by program (`scratch/reachcheck.py`, 200,000 calls with mixed bounds).

## 1. The search

`scratch/monotone.py`, with the values of NOTE-7 for m = 0 and m = 1, on 180,000 random words with ≤ 7 letters and jumps ≤ 4, also words that are not reached from any 0 N:
- the value falls with each of the calls tried (1 to 3 copies), also for words not reached from 0 N; so on these words it behaves like an upper bound of the rank;
- the value for m = 0 is never above that for m = 1;
- lifting contents (section 2) never lowers the value, neither for m = 0 nor for m = 1.

*Limit of this test:* for words not reached from 0 N I do not know that the values are the ranks. So it is evidence, not a proof.

## 2. Why it is true, and where the difficulty lies

A leaf with more reach does not have the old call any more. Say it stops at c′ below c. The old call puts copies of the contents X of c into the new points, the new call copies of the contents of c′. Those are T p(X): X with something before and a point p around it, perhaps several times. All these p were passed, so kind p ≥ kind of the leaf > kind of the new point.

**The invariant.** Order between forests (`Emb`):
- kinds may grow; points may be inserted;
- **all contents X of a point of kind q may be replaced by T p(X), if kind p ≥ q.**

**The one step that matters.** Let p have been inserted above q in this way, and let a leaf of kind i come down from above. If p stops it, then kind p < i, so also q < i, and q would have stopped it at the latest. The contents of p are the contents of q in the smaller word. So nothing is lost. If p does not stop it, it goes on and copies more.

With greatest reach this closes: each call in the smaller word is answered by one or more calls in the greater (`sim`). The other calls needed only take away last letters and lower a leaf.

**What this says in general.** To compare two rules it is enough that the *greater* rule alone is monotone under the changes by which its calls differ from those of the smaller one. Then rank(m) ≤ rank(m′) follows by induction over the greater system [hand]. So the question for finite m′ is a question about one system: *does lifting the contents ever lower the rank for m′?*

**Why finite m′ > 0 resists.** There the reach is counted, and an inserted p uses up one of the m′ steps. A leaf then stops one point too early and loses what stands before that point. The single call is really smaller; only the whole rank may make up for it. By the formula it does for m = 1: the countable v of NOTE-7 is taken of the lifted contents, and that is at least as large. So a proof needs more than one call against one call.

## 3. More freedom, less rank

Let leaves pass over points of any kind and stop at the bottom. The word 0 1 4: a leaf of kind 2 above a point of kind 0.
- Usual rule: it stops at the letter 1, and the rank is at least that of 0 3: Γ₀ for m = 1 [Lean, NOTE-7], Bachmann–Howard without a bound [source].
- With more freedom for this one leaf (all later leaves as usual): 0 1 4 → 0 1 3 4 6 7 9 10 …. Between any two points of kind 1 there is now a point of kind 0, and the rank is φ₂(0) [hand, values computed].

So the extra reach is a trap: the wall of kind 0 is copied along. The condition "pass only points of at least the own kind" is what makes more reach harmless.

## 4. Only the number counts

*From below* (`count_below`; by hand in NOTE-7, now in Lean): replace each kind by the number of unlimited kinds up to it. This needs nothing about the other leaves.

*From above* (`count_above`): code each word in the unlimited system with K+1 levels. Let n be the number of unlimited kinds ≤ k.
- Contents: always begin with a fixed forest π of leaves.
- k unlimited, or 0: a point of kind n.
- k lying e steps above the last unlimited kind: a point (n+1) that contains e−1 leaves of kind n+1 and then a point n with the contents.

*Why it works.* The inner point n is a wall for the leaves of kind n+1, so a coded leaf "stops at the parent"; for the really unlimited leaves the coded point stays passable. When an unlimited leaf goes down by one, it needs the leaves of the level below; they stand ready in π.

One level more than K is needed: for K = 0 and m = 0 the ceiling is φ_ω(0), above ψ₀(Ω₁) = ε₀.

*Not covered:* other leaves with a positive finite bound. The table of NOTE-7 lets one expect the same upper limit ψ₀(Ω_(K+2)). The code above does not give it, since its wall stands at the parent.

## Open

* **19. Lifting contents for finite reach.** For the rule "at most m points", m ≥ 1 finite: is the rank of … q(T p(X)) … at least that of … q(X) …, if kind p ≥ q? With it the statement of outpost 18 holds for all bounds. *First case:* m = 1, jumps ≤ 2, where ordinals below Γ₀ are at hand in Lean.
* **20. The upper half of section 4 with bounded instead of no reach for the others.** A code would have to keep the contents of the m-th point below, as the v of the formula does.

**Weak points.** The ordinals of the unlimited system are taken from the source, not proved here. Forests are a little more than words, since in a word the jumps of siblings do not rise. For ranks this does no harm: raising the earlier siblings to the later ones is a step up in `Emb` [hand]. I did not look for these statements in print.
