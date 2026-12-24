# audit-combined-7: second reader for `ktlX` with `ktl_main`, and for the data of patterns for ξ ↦ β + ξ

24 December 2026, Claude (Opus 5.6), subagent. Not the author of either part. Read: `RoadWeakBaseKrsSent`, `RoadWeakBaseKrsMain` (agent E); `FctB`, `DatB`, `OccB`, `OccF`, `LeaP`, `CmpP`, `occBX`, `supBX`, `cmpPX`, and the statements `occ_iff`, `least_sup`, `cmpP_iff`, `dat_abs` in `RoadWeakBaseOcc*` (agent C).

**No error** in a definition, a formula or a statement.

## Weak or missing

1. All readers so far are sessions of the same model as the authors.
2. Not read again: `Kt`, `Kem`, `QO`, `KTl` (N:audit-kruskal), `ClosedB`, `CopB`, `LeastB`, `EasR`, `TigR`, `ValR`, `ISig2` (N:sentences-2). I looked at the second group only to compare `FctB` with `CopB` clause by clause.
3. "All well-orders and all β together" in the text of `occ_iff` and `cmpP_iff` can be misread. The set F may depend on the well-order and on β; one F serves all patterns. The definitions and the sentences say this rightly.
4. `ktl_notions` uses `leng`, `nth` and `ent`; the list of what a reader needs, at the head of `KrsMain`, does not name them.
5. The head of `OccDat` says that data do not depend on X "as long as X contains the exponents and β". `dat_abs` needs only that the smaller order contains the exponents of the tuple. The theorem is stronger than its description.
6. In `CmpP` a pattern that occurs but has no least copy counts like one that does not occur. The definition says so; that least copies exist is another statement (`LeaB`).

## (a) The formula `ktlX`

Variables count from the innermost quantifier.

| Formula | Variables | Reading |
|---|---|---|
| `qoX D L` | x = v0; x, y, z = v2, v1, v0 | (x, x) ∈ L for x ∈ D; transitive on D. L may have pairs outside D |
| `seqX G P` | n = v1, x = v0 | G is total and has one value (`funX`), and all values are in P |
| `pairX G φ` | i, j, x, y = v3, v2, v1, v0 | i < j, x = G(i), y = G(j), φ(x, y) |
| `wqoX D L` | G is set 0, so D and L move up by one | every sequence in D has i < j with G(i) ≤ G(j) |
| `treesX T D` | t; q; then a or a, b or a, b, c, the last one v0 | t ∈ T iff t = q[], q[a], q[a, b] or q[a, b, c], with q ∈ D and a, b, c ∈ T, in this order |
| `embsX E L` | p, k, x, q, l, y = v5, …, v0 | [] goes into every list; no nonempty list into []; the list p[k], x goes into q[l], y iff it goes into y, or x goes into y and p[k] is embedded in q[l]: [p[k]] goes into l, or p ≤ q, k goes into l, and l = [] if k = [] |
| `concX D L` | T, E, G are sets 2, 1, 0; D, L move up by three | if T, E satisfy their clauses and G is a sequence in T, there are i < j with ([G(i)], [G(j)]) ∈ E |
| `ktlX` | D = 1, L = 0 | `qoX` and `wqoX` imply `concX` |
| `allX` | the same | `ktlX` without `wqoX` |

T and E stand under "for all". This is harmless: T is determined, a solution E exists, and all solutions agree on lists of trees (`treesX_iff`, `fe_embs`, `embs_fe`).

**`ktl_main`**: the three derivations are implications inside the language. The meaning of `ktlSent`, `oneSent` and `codSent` is written out rightly; `ktSent` is as in `rca_main`. In `oneSent` L is equality on all numbers, not only on {0}; this makes no difference, since the only label is 0.

Controls:
* **`ktl_again`** [Lean, `scratch/Link.lean`]: in every model of RCA₀ `ktlSent` is true iff C's statement `Again 𝔐 three` holds, which has the three printed clauses of Definition 1.5. So point 3 of N:kruskal-sentence is settled as far as models go: the formula does not contain the printed clauses, but the sentence says the same.
* [computation, `scratch/embs.py`]: the clause of `embsX`, copied from the formula, against Definition 1.5 by trying all choices of subtrees: all 471 trees with at most 4 nodes and labels 0 ~ 1 < 2, that is 221841 pairs; 25574 embedded, no difference.

## (b) Data of patterns for ξ ↦ β + ξ

| Item | Verdict |
|---|---|
| `FctB` | five kinds of facts, the kinds of `CopB`: y_p = 0; steps with p ≤ p′ and q ≤ q′; y_q = y_p + ω^e with p < q; β + y_p = y_q; y_q is a value. The restrictions on places are the same as in `CopB`, so nothing is lost (`dat_iff`) |
| `DatB` | P = (number of places, increasing list of all true facts). The list is a least code (`Tup`), so P is unique (`datB_uniq`) |
| `OccB`, `OccF` | P is the datum of a closed tuple; one set F for all P, for given X and β |
| `LeaP` | closed, datum P, and no closed tuple with datum P is smaller at any place. Tuples with the same datum have the same length, so the bound p < len c is right |
| `CmpP` | ((P, p), (Q, q)) ∈ F iff least tuples c, c′ exist, p and q are places, and c_p ≤ c′_q. `CmpB` has < instead of ≤ and says nothing about tuples that are not closed; both are said in the text |
| `occBX`, `supBX`, `cmpPX` | right; indices read one by one. In `cmpPX`: P, Q, p, q = v3, v2, v1, v0, under the two new quantifiers v5, v4, v3, v2, with c = v1, c′ = v0, β = v6 |
| `occ_iff`, `cmpP_iff` | right as described |
| `least_sup` | every linear order; s may be any number whose entries are names; the least one is contained in each closed tuple that contains the list |
| `dat_abs` | right, see point 5 |

Control: `occ_read` [Lean, `scratch/Read.lean`]: if P occurs, there is a closed tuple such that each of the five kinds of entries of P says what the table in N:nam-occurrence says, with the conditions of `CopB` on the places.

Axioms of both controls: the three standard ones.

## Suggested text

Each old text occurs exactly once in its file.

ROADMAP.md: "[Lean, not audited, N:nam-occurrence]" → "[Lean, second reader N:audit-combined-7, N:nam-occurrence]"; "[Lean, not audited, N:kruskal-sentence]" → "[Lean, second reader N:audit-combined-7, N:kruskal-sentence]".

ROADMAP-DETAILS.md: "[Lean, `RoadWeakBaseOcc*`, not audited, `lanes/main/agents-2026-12-23/nam-occurrence/NOTE.md`]" → "[Lean, `RoadWeakBaseOcc*`, second reader `lanes/main/agents-2026-12-23/audit-combined-7/NOTE.md`, `lanes/main/agents-2026-12-23/nam-occurrence/NOTE.md`]"; "[Lean, not audited, `lanes/main/agents-2026-12-23/kruskal-sentence/NOTE.md`]" → "[Lean, second reader `lanes/main/agents-2026-12-23/audit-combined-7/NOTE.md`, `lanes/main/agents-2026-12-23/kruskal-sentence/NOTE.md`]".
