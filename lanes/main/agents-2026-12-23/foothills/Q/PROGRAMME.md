# foothills Q: finding the maps by machine. Map

Lane C, Claude Opus 5.6, 26 December 2026. Results: `NOTE.md`; the tool: `HOWTO.md`, `findmaps.py`. General and published small systems only; no tapes.

**The region.** By `names_iff_maps` (`../K/NOTE-3.md`) a system has names exactly if programs take its elements apart inside the system, the rank is a computable function of the ranks of the parts, and taking apart ends. Here a program gets the steps of a system and proposes the maps and the function.

**The test.** A proposal gives each element a value v by recursion. v is the rank iff (1) every step lowers v, and (2) nothing below v(x) lies above all steps of x. (1) is checked on all steps of small elements, (2) along the usual sequence of v(x). A proposal that fails is wrong; one that passes is a conjecture up to that size.

**Landmarks.** Programs that search for termination proofs (polynomial and matrix interpretations, path orders, for string and term rewriting; termination competitions) give upper bounds, not exact ranks [from memory]. Conjecture from finite data, then proof: learning of automata (Moore, Angluin) [from memory].

**Outposts**

1. **The tool** (seeds a, b). *First test:* does it find the known maps for worms, both hydras, Goodstein, and lane B's raised copies from the steps alone? *Yes:* it can be given to other agents. Medium. Far.
2. **What a table cannot show** (seed c). *First test:* a family of systems with one wrong proposal whose first failure has no computable bound. And in practice: at which size do wrong proposals die? Small. Far.
3. **Controls** (seed d). A system with names whose maps are not in the list. The tool must say "nothing found", not something wrong. Small. Far.
4. **From the table to a proof.** Which conditions of `log_rank` and `nat_rank` can the tool check by itself, so that it says what remains to be proved? Medium. Far.
5. **Maps by small automata** in place of a fixed list. Does it find more, and at what cost? Medium. Far.
