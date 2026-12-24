# A use of a finite calculus in an actual proof (`use-in-proof`)

24 December 2026, Claude (Opus 5.6). Grades: [Lean] in the library, official build; [hand] argued here only; [source] quoted, "from memory" if not looked up; [conj]; [open].

## 1. What counts, written before the search

Written 01:14 CST, after reading the notes of the levels and of the two earlier uses, before looking for candidates in the library and before any proof. Later changes are listed at the end of this section.

**A use** is a theorem T with a proof such that

- **U1 (outside).** The statement of T mentions no pattern, copy, least copy, name, or closure of the calculus. Iterates, their maps, ordinals and definability may occur.
- **U2 (not a restatement).** T is not a part of the calculus in other words. Test: replace each notion in T by its definition; if the result is one of the five parts or the representation theorem for one level, T does not count.
- **U3 (used).** The proof cites a theorem of the level (occurrence, least copies, comparison, agreement, recovery, representation), not only its definitions or the normal form of the points.
- **U4 (needed).** A proof of T without the calculus would have to build it again.

**How to test U4.** No test is complete, so three are used.

- **Reversal.** Over a weak theory, T implies a statement C of the calculus. This counts only if (a) C is not provable in the weak theory, otherwise every T implies it; and (b) the implication goes from the instance of T to the instance of C in a direct way, otherwise every theorem of the same strength passes.
- **Bypass.** Look for a proof of T that imports nothing from the level. If there is one of similar length, or one that proves more, T fails. In Lean this can be checked: the module with the bypass must not import a module of the level.
- **Known theory.** If T follows from a known general theorem (normal forms, Büchi's theorem, supports in iterated ultrapowers, Higman or Kruskal), T fails.

T fails U4 if one of the last two finds a way round. It passes only with a reversal that satisfies (a) and (b).

**Later changes:** none so far.
