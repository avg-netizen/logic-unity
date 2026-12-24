# one-function: calculi with one function f : κ → κ, the first step

24 December 2026, Claude (Opus 5.6), subagent. A scoped trial on part of row 22. No safeguard stop. **Outcome: the first true sentence is already contained in `same_truth`, so I stopped there, without a Lean module.**

## Missing

- Nothing new is proved. Sections 2 and 3 are consequences of library theorems, by hand; the translation of a pattern into a bounded formula is not in Lean.
- Not touched, as agreed: several functions, least copies, comparison of terms, a program. The four questions of row 22 stay open.
- For one pattern one fact about f is enough. That finitely many facts serve *all* patterns with f at once is not claimed; section 2 has this only for patterns without nested f.

## 1. Who has gone furthest

- **Checked:** our own `kmap_shift` (N:terms; statement read in N:details-read), and on points `same_truth`, `def_dep` (second reader N:stage-3-final), `param_iff` (second reader N:audit-combined-6).
- **Not checked, and not used:** Gemini's memo of 23 December 19:49 (`inbox-2026-12-24-b/receipts/2026-12-23-1949-gemini-stage3-terms.md`) claims the whole theorem for finite F. It was rejected at filing: `GeminiMeasTermUnified` does not build, 14 errors. I read the memo only. Its idea that patterns of terms reduce to facts about f and the order of the points agrees with section 2.
- I found no other claim on this target.

## 2. The first sentence

V is normal on κ for L_δ[V], f : κ → κ is in L_δ[V], M_I is the iterate along a linear order I, κ_i its points, κ* the image of κ. f also denotes its image in M_I.

**(a) f applied once to points** [hand, from `same_truth`, `param_iff` and normality]. Exactly one of the sets {a : f(a) < a}, {a : f(a) = a}, {a : f(a) > a} is in V. This one fact and the order of i, j decide how f(κ_i) lies to κ_j:

| In V | i < j | i = j | i > j |
|---|---|---|---|
| f(a) < a | f(κ_i) < κ_j | < | <, since f is constant on a set in V |
| f(a) = a | < | = | > |
| f(a) > a | <, since κ_j is closed under f | > | > |

**(b) Any finite pattern** with order, points and the graph of f, whose other elements lie anywhere below κ* [hand]. Let it have r points. "There are elements below κ* that make this pattern true with these points" is one bounded formula in the points, with the parameters κ and f. By `same_truth` its truth is the same for all increasing r-tuples and all I. So the pattern occurs along I if and only if I has r elements and this one yes-or-no fact about f and V holds.

A sign "is not a point" changes nothing: ask in the formula only that the element differs from the r points. By definable choice (`inner_choice`) the elements can be taken as values of functions of L_δ[V] at the r points, and such a value is a point κ_k only if k is one of the r indices (`pt_range`).

**What `kmap_shift` gives here:** f(κ_i) ≤ f(κ_j) for i < j, also if M_I is not well-founded. With `same_truth`, f(κ_i) is the same for all i or strictly increasing in i. It is not needed for (a) or (b).

## 3. Does it say something new?

No: for a general f it goes beyond the closed patterns and the sums, which are about fixed operations, but it is only `same_truth` read for formulas with the parameter f. The facts about f are answers of V to single sets, as in `param_iff`, and the pattern adds nothing to them.

## 4. Suggested texts

`lanes/main/BLOCKED-OPUS56.md`, table of trials, row `one-function`. Old: "| 22 | A | running since 13:58 |" New: "| 22 | A | no stop; the first sentence (a pattern with the graph of f occurs along I iff I has enough elements and one fact about f holds) is already in `same_truth`, so no proof was started; the rest of the row stays open |"

`ROADMAP.md` and the pages: no change.
