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
9. **Finitely many types as a theorem.** *Conjecture:* let a terminating system have finitely many letters, and let the parts below a letter have finitely many types (what they can answer). If the rank of a whole is bounded by one operation on ordinals applied to its pieces, then the ranks stay below the closure point of this operation with number (letters × types). *Test:* derive sections 1, 2, 6 of the note from one statement. *No:* find a system with finitely many types and unbounded ranks. *Yes:* the guide becomes a theorem. Small to medium, best ratio.
10. **Infinitely many types, but ordered.** One stack beside a counter that can only be tested for zero. *Question:* is there a bound between the two extremes? *Test:* one letter on the second stack. Medium.
