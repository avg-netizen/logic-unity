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
4. **A bound for the ranks** (seed c). Answered up to one ε-number, by hand (`NOTE.md`, section 4). DONE in part: a direct bound ω^(ω^K) if no top word lies in the union of the permitted sets (`FoothillBound.rank_lt`, `rank_lt_union` [Lean]). *Open:* rare sets that differ from letter to letter, from three letters on.
5. **Which condition is exact?** ANSWERED for sets given by automata (`NOTE.md`, sections 6 and 7): in general no condition that can be read off; for one set closed under parts: no word greater than its tails [Lean, `FoothillTop.one_iff`, for every closed set]. *Open:* closed sets that differ from letter to letter (`top_in` gives one direction). The question as it stood: Rareness is sufficient, not necessary. *Question:* is it enough to test it on infinite words that are themselves left behind by a run? *Test:* in the proof, the limit y must be shown to be such a word before rareness is used. *Yes:* a condition close to `wf_iff`, but still readable. Small to medium.
6. **Termination as a question about one word.** DONE: undecidable over two letters (`FoothillTwo.wf_iff` [Lean] with a machine [hand, tested]); decidable for one closed set. *Open:* the same from one given word. The question as it stood: Let the sets F(b) be given by finite automata. Is it decidable whether all runs end? By 3 one looks for one infinite word with a simple law. *Test:* two letters. *Yes:* a program that decides termination of copying systems. *No:* undecidable already with regular rules. Medium, best ratio.
7. **Trees in place of words.** DONE as far as it goes (`NOTE.md`, section 9): the law and a converse hold [Lean]; an exact condition fails, because "up to an ancestor" is not closed under parts and tails measured from their first letter can fall without end. The question as it stood: A leaf is taken off and a part between it and an ancestor is copied. The run leaves an infinite branch with side trees. *Question:* which condition replaces rareness, and does the analogue of 3 hold? Medium.
8. **One given starting word** (from the second climb). With regular rules, is it decidable whether all runs from a given word end? The machine of section 6 does not help, it has finitely many positions from a given start. *Idea:* let the word grow by the number of free copies, and use losses as in lossy counter machines. Medium.
9. **The live words as Lyndon words** (from the second climb). `live_iff` says that a live word is a beginning followed by a word greater than its tails. ANSWERED (section 11): not the product, but the pre-top words from every place do. The question as it stood: do factorisations into Lyndon words give a direct bound for the ranks (outpost 4)? Small to medium.
10. **How large is K?** (from the third climb). For closed P without top words, K measures how the periodic words of P lie. *Question:* a bound for K from an automaton for P, and is every countable size reached? Small.
11. **Letters one after the other** (from the third climb). A direct bound for rare sets from three letters on: use the order of section 11 for the letters that still occur infinitely often, and nest. *Test:* three letters, F(b) with at most one b. Medium.
