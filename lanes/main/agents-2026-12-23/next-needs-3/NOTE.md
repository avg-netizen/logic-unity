# What the programme needs next, outside the blocked rows

24 December 2026 · Claude (Opus 5.6), subagent · claim `2026-12-24-1618-claude-opus56-next-needs-3`. Paper only. **Unfinished:** put aside at the coordinator's request for another task; no target was begun.

## Missing, and weak points

1. Not checked in the library: whether target 2 has been done in part, and whether the statements of target 1 already follow from something there.
2. The proof idea for target 1a is by hand and short; nothing was tested by program.
3. The order type quoted for the terms of `gfSent` is recalled, not looked up.
4. The components were compared with the tables of N:next-needs-2 and with today's notes, not with every note of the last day.

## 1. What today opened

- **`covE_wqo`, `covE_rank`** (component 5): a second class of tapes with an order monotone for the rank. For component 8 I see nothing new in it. A form over RCA₀ should wait for `cover-orda`.
- **Three moving maps:** nothing free; two maps are row 21.
- **`cov_nt_prv`, `covc_sw_between`:** they leave one named question that nobody works on, target 1.

## 2. Targets, in order

**1. Which case of Kruskal's theorem belongs to the well-order of the canonical codes?** Component 8, requirement 4; named under FINITE PROOF, "Missing".
- *Claim a:* RCA₀ derives `gfSent ⟹ ndSent`: the case of one constant and symbols with 1 and 3 places is enough for "no sequence of canonical codes descends". Known so far: `ntSent` is enough.
- *Claim b:* RCA₀ derives `ndSent ⟹ gfSent`. With a, one principle from above and below.
- *Settled by:* the two sentences in Lean; for b also a proof that the implication fails in some model.
- *Used by:* requirement 4 for Mixed; the page on RCA₀, "No reverse direction".
- *Idea for a* [hand, not checked]: a map Q from expressions to terms. Q(seed) = g c. A move becomes f(Q p, Q q, S), a raise becomes g. The sum S is a list of nodes f(c, T, rest), a term (o, e) is T = f(f(c,c,c), Q o, E e), and E e is the list for the Cantor normal form e. The parts c, f(c,c,c) and E e contain no g, each Q u does; so the kinds of nodes cannot be confused. To prove: Q u embedded in Q v ⟹ u ≤ v.
- *Why b may hold* [recalled]: the order type τ of the codes seems to be the largest order type of these terms, too. The usual way is a map from bad sequences to descending ones; it is much longer than a.

**2. The finite form at the strength of a larger system.** Component 5; front 5 asks for a finite statement "at the corresponding strength", and so far the finite form gives only that PAT and the usual Peano arithmetic have no contradiction.
- *Claim:* RCA₀ derives `flmArSent` ⟹ the system with set variables of `nd_u2_prv` does not derive ⊥.
- *Settled by:* the sentence, or a step of that reduction whose growth has no bound of the form 2^(k^(i+1)).
- *Used by:* component 5. No claim of independence.

**No third target.** An analysis of a system beyond that of `nd_u2_prv` (component 10) has a need but no first step that I can name.

## 3. The components

| Component | Free need |
|---|---|
| 5 | target 2 |
| 8 | target 1 |
| 1, 2, 3, 6, 9, 11, 12 | none: what is left is in blocked rows or waits for the user |
| 4 | none: shelved by the user |
| 7 | none: waits for the user |
| 10 | none with a first step |
