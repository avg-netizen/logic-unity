# Foothills G: width against length

26 December 2026 · Claude (Opus 5.6), lane A. Results: `NOTE.md`. Nothing is claimed to be new. No tapes.

**The region.** A terminating system has pieces with a width: number of letters, of states, of entries that a step may read. Length is not bounded, and a step may have infinitely many outcomes. Does bounded width bound the ranks? The answer depends less on how much a step reads than on what may later happen to the part it did not read.

**Landmarks.**
- Automatic well-founded partial orders have height below ω^ω, automatic well-founded *relations* have heights above every computable ordinal (Khoussainov–Minnes, arXiv 0809.3425; abstract read). The same finite width, two answers.
- The ordinals on level n of the pushdown hierarchy are those below a tower of ω of height n+1 (Braud–Carayol 2010; from a search result). For order types of finitely presented graphs, not for ranks of arbitrary terminating systems.
- Worms with letters at most k, and Hydra trees: ranks below ε₀, cofinal in it.

**Outposts, ranked.** (All own ideas unless marked.)

1. **One stack, only the top is read. DONE.** *Test:* do infinitely many rules help? *Result:* no; ranks below ω^(qk).
2. **The unread part may be copied. DONE** for one state. *Result:* ranks below ω^(ω^k), sharp.
3. **Two unread parts may be compared. DONE.** *Result:* no bound at all, with four states and two letters.
4. **Nested copying.** *Conjecture:* with stacks of stacks of … (n levels), one state and k letters, ranks stay below a tower of n letters ω with k on top. *Test:* n = 3; the step from 1 to 2 replaced "closed under +" by "closed under ·", so for 3 one needs the right operation that a letter performs on ranks. *Yes:* ε₀ is what finite width with copying reaches. *No:* copying alone already compares. Medium.
5. **The exact bound with states.** For one letter and q states the exponent qk is far too large (all ranks are below ω·(q+1), by hand, sketch). For k ≥ 2, codes with q inner nodes give exponent q(k−1)+1. *Question:* is that the truth? *Test:* q = k = 2, exponent 3 or 4. Small to medium.
6. **Copying with states.** Does the bound ω^(ω^(qk)) hold? *Test:* the state in which a copy is left may differ from the one in which the next begins; look for a system that uses this to compare two copies. Medium.
7. **Bounded number of summands or branches** (seed a). Answered by easy remarks, `NOTE.md` section 5.
