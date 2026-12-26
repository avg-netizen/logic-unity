# Foothills G: width against length

26 December 2026 · Claude (Opus 5.6), lane A. Results: `NOTE.md`. Nothing is claimed to be new. No tapes.

**The region.** A terminating system has pieces with a width: number of letters, of states, of entries that a step may read. Length is not bounded, and a step may have infinitely many outcomes. Does bounded width bound the ranks? The answer depends less on how much a step reads than on what may later happen to the part it did not read.

**Landmarks.**
- Automatic well-founded partial orders have height below ω^ω, automatic well-founded *relations* have heights above every computable ordinal (Khoussainov–Minnes, arXiv 0809.3425; abstract read). The same finite width, two answers.
- The ordinals on level n of the pushdown hierarchy are those below a tower of ω of height n+1 (Braud–Carayol 2010; from a search result). For order types of finitely presented graphs, not for ranks of arbitrary terminating systems.
- Worms with letters at most k, and Hydra trees: ranks below ε₀, cofinal in it.

**Outposts, ranked.** (All own ideas unless marked.)

1. **One stack, only the top is read. DONE.** *Test:* do infinitely many rules help? *Result:* no; ranks below ω^(qk).
2. **The unread part may be copied. DONE.** *Result:* one state: ranks below ω^(ω^k), sharp, no hypothesis on erasing.
3. **Two unread parts may be compared. DONE.** *Result:* no bound at all, with four states and two letters.
4. **Nested copying. CLOSED for now** (coordinator; waits for the user's word, with lane C's outpost 10).
5. **The exact bound with states, one stack. DONE.** *Result:* q(k−1)+1 for k ≥ 2; lower half in Lean, upper half by hand.
6. **Copying with states. DONE.** *Result:* no comparison is possible, a bound stays; but the number of levels is exponential in q, so ω^(ω^(qk)) is false.
7. **Bounded number of summands or branches** (seed a). Answered by easy remarks, `NOTE.md` section 5.

**Thrown up by the second climb.**

8. **How many levels do q states give with copying?** Between 2^(cq) and q·k·2^(q²). *Test:* can the copies compare blocks whose length is q², with the position written on the stack in place of the state? *Yes:* all types count. Medium; more a question of counting than of principle.
9. **Finitely many types as a theorem. DONE.** *Result:* a principle on ordinals (`Pieces`), from which the bounds for one stack and for copying follow, and a form with five points that can be read off the rules (`Terms`). Finitely many types alone are not enough: pieces and messages must be finitely many too, or ordered.
10. **Infinitely many types, but ordered. DONE.** *Result:* one stack and a counter: without a test for zero a bound between the extremes, at least ω^ω and below ω^(ω·(qk+1)); with the test none.

**Thrown up by the third climb.**

11. **The true bound for stack and counter.** *Conjecture:* about ω^(ω+qk). *Test:* can the level of a letter depend on the counter a second time, above ω^ω? *Yes:* the exponent grows like ω·j. Small to medium.
12. **d counters without a test, or copying beside a counter.** Kinds are ordered like ℕ^d. *Conjecture:* exponents below about ω^d·qk, and with copying a counter that is copied along may lift the double exponent in the same way. *Test:* (Pass) for exits in ℕ^d, where largest exits need not exist. Medium.
13. **Which part of reading in turns does the harm? DONE.** *Result:* with at most c turns ranks stay below ω^(qk)·(c+1). In general the rank is that of the turns, times the bound for what happens between them.
14. **At most c turns during the life of each letter**, any number in all. *Conjecture:* there is a bound, since a part can then still answer in finitely many ways only. *Test:* the rank of the two stacks together is no longer a sum over turns. Medium.

The region is left here (coordinator, 26 December).
