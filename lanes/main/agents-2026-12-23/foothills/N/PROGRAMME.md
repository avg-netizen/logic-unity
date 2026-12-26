# Foothills N: termination without ordinals

26 December 2026 · Claude (Opus 5.6), lane A. Results: `NOTE.md`. Nothing is claimed to be new. No tapes.

**The region.** Usually a system is shown to end by giving each configuration an ordinal. Lane B found a proof without one (`back_wf`, foothills/B/NOTE-5.md): a run without end leaves an infinite word behind, copies of copies have a limit, and the limit is simpler. What does this method need, how strong is it, and what does it say about ranks?

**Landmarks.**
- Minimal bad sequences (Nash-Williams): the general lemma is equivalent to Π¹₁-comprehension (Marcone; from a search result, arXiv 2001.06380 for the variant with Kruskal's theorem). Lane B's method takes limits of one word only; for a fixed number of letters it stays inside ACA₀ [hand, lane B].
- A termination proof for the hydra without ordinals, through Kruskal's theorem: Endrullis, Klop, Overbeek, arXiv 2001.08478 (from a search result).
- Last visits are the usual tool for pushdown systems.

**Outposts, ranked.** (Own ideas unless marked.)

1. **One theorem with hypotheses that can be read off the rules** (seed a). DONE: `Limit.wf_of_rare`.
2. **Is there a ceiling?** (seed b). DONE: none, over three letters already (`LimitRanks.rank_le`); over two letters ω^ω [hand].
3. **Is the infinite word more than a tool?** DONE: all runs end if and only if there is no such word (`Limit.wf_iff`).
4. **A bound for the ranks** (seed c). Answered up to one ε-number, by hand (`NOTE.md`, section 4). *Open:* a direct bound, without proof theory.
5. **Which condition is exact?** Rareness is sufficient, not necessary. *Question:* is it enough to test it on infinite words that are themselves left behind by a run? *Test:* in the proof, the limit y must be shown to be such a word before rareness is used. *Yes:* a condition close to `wf_iff`, but still readable. Small to medium.
6. **Termination as a question about one word.** Let the sets F(b) be given by finite automata. Is it decidable whether all runs end? By 3 one looks for one infinite word with a simple law. *Test:* two letters. *Yes:* a program that decides termination of copying systems. *No:* undecidable already with regular rules. Medium, best ratio.
7. **Trees in place of words.** A leaf is taken off and a part between it and an ancestor is copied. The run leaves an infinite branch with side trees. *Question:* which condition replaces rareness, and does the analogue of 3 hold? Medium.
