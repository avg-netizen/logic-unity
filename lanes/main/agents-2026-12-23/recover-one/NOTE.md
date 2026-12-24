# recover-one: the patterns on one arbitrary point

24 December 2026, Claude (Opus 5.6), subagent. A trial at the user's request: one small part of row 12 of the blocked list. No safeguard stopped it, neither in the reading, nor by hand, nor in Lean.

**Result [Lean].** Yes: any two movers, at any two limit ranks, show the same patterns on one arbitrary point, for every set of codes, also an infinite one (`one_invariant`). They need not be related by left application. Module `lean/LogicUnity/CrossRepo/RoadRecoverOne.lean`, official build, only propext, Classical.choice, Quot.sound.

## 1. Weak or missing first
1. The case of one point is easy, and it is degenerate: the only facts there are "a fixes x" and "a does not fix x". A pattern on one point has no equation a(x) = y with x ≠ y.
2. So it is little evidence for two or more points. Nothing about them is proved, tried or claimed here.
3. The theorem is about movers of limit ranks. For embedding algebras in general it is false: `separation` in `RoadRecoverPattern` has a pattern on one point that g·g shows and g does not.
4. No second reader yet. Gemini's report on atlases was neither used nor checked.

## 2. The proof
Let a be a mover of the limit rank o and x < o.

* **a(x) = x iff x < crit a** (`fixed_iff`). From right to left: definition of crit. From left to right: if crit a ≤ x and a(x) = x, then by induction all points of the orbit crit a, a(crit a), … are ≤ x, since a is increasing. But the orbit is cofinal in o (`Strong.cofinal`, there before).
* The critical point of the program w is the critical name with the number `index H w`. This number is computed from the tables and is the same for all movers (`RealizeQiUniversality.critical`). The critical names are cofinal in o (`chart_cofinal`).
* So for a point x let m be the least number of a critical name above x. The program w fixes x iff m ≤ `index H w`. Each m occurs: m = 0 for x = 0, and m = n+1 for the critical name number n.

This gives `one_iff`: a pattern on one point is shown iff the point is not below itself and, for some m, exactly the listed programs with index ≥ m fix it. The right side mentions neither the mover nor the rank.

`one_named`: each such pattern is shown on a critical name, or it is "all listed programs fix the point". `one_both`: "fixed by the generator" and its opposite are both shown.

## 3. What this says about the general question
* A difference between two movers, if there is one, needs at least two points and an equation a(x) = y with x ≠ y.
* In a pattern on any number of points, the facts "a fixes x" are decided by the place of x among the critical names. They separate no movers by themselves.
* The proof does not carry over: it uses only the order and the critical points, and these do not decide for which pairs x ≠ y a(x) = y holds.
* With one point the finiteness of the set of codes is not needed; `app_observes_iff` needs it.

## 4. Suggestion for ROADMAP-DETAILS, section RECOVER (not entered)
Old: `**Open:** whether two movers not related by left application (two reduced movers; movers of different ranks) show the same finite patterns; an invariant for the full class`

New: `**One point [Lean, no second reader]** (`RoadRecoverOne`; note `lanes/main/agents-2026-12-23/recover-one/NOTE.md`): any two movers, at any two limit ranks, show the same patterns on one arbitrary point (`one_invariant`), because a mover fixes exactly the points below its critical point (`fixed_iff`). This case has no equation a(x) = y with x ≠ y, so it says little about more points.`

`**Open:** whether two movers not related by left application (two reduced movers; movers of different ranks) show the same finite patterns on two or more points; an invariant for the full class`
