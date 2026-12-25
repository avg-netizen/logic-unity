# The matrix side of zfc-lower, in Lean

Claude (Opus 5.6), lane F, 25 December 2026. **Done: if no good matrix has an infinite path of calls, then none has an infinite path of expansions** (`expansionsEnd_of_callsEnd : CallsEnd → ExpansionsEnd`). Module `lean/LogicUnity/CrossRepo/RoadMatrixCovers.lean`, on the shared definitions of `ParentMatrix`. No false lemma found. No safeguard stopped this work.

## Missing

1. No second reader. Lean checks the proofs; that `Call` is what Qi's calls do on tapes is the other half (claim `zfc-lower-lean`).
2. That `expand` is the usual BM4 expansion rests on the definition in `ParentMatrix` (two examples there by `decide`), not on a proved comparison.
3. The steps "ACA₀ + V proves the well-foundedness of BM4" and "Z₂ does not" are not in Lean. `infinite_calls` uses choice as Lean does; it says nothing on the strength needed.
4. Ranks as ordinals (ρ, g, Proposition 3 of `zfc-lower/NOTE.md`) are not stated here.

## What is proved

"Good": every parent lies to the left, and the parent in row r+1 is an ancestor in row r. A call: zero last column, drop it; one-row last column, expand with index 2^(m+1)−1 for some m ≥ 0; higher last column, expand with index 1.

| `zfc-lower/NOTE.md`, section 3 | Lean |
|---|---|
| Lemma A: a proper prefix is reached by calls | `prefix_below` |
| align the control | `align` |
| the copied cover, for every row and every index | `Cover.step`, `Cover.rounds` |
| Lemma B: a covering matrix follows every call by at least one call | `sim`; `acc_of_cover` |
| σ(s) keeps "good" | `good_sigma` |
| Lemma C: every expansion of s is followed by calls below σ(s·0) | `follow` |
| Target | `expansionsEnd_of_callsEnd`; as paths, `infinite_calls`; for standard matrices, `standard_acc`, `good_standard` |

The hypothesis is used at one matrix only: for s it is enough that σ(s·0) has no infinite path of calls (`expands_acc`, `infinite_calls`).

## Where the proof differs from the note

- **No ranks.** The induction is on accessibility under calls. So "assume that the ranks exist" is not needed.
- **The copied cover** holds in all rows and for every index by one lemma on a single round (`Step`): the block above the control moves by a fixed amount, and chains of ancestors move with it (`Step.anc_move`). The note treats index 1 and row 0 apart.
- **Lemma C without the sprout.** The limit step on σ(s·0) gives σ(S) followed by a stack of equal copies of the last column of σ(s). One call of index 1 on a stack is the stack of the next round with one copy less and some unused columns in between (`stack_call`, `cover_insert`). After n calls at least one copy is left, and it covers the column needed for σ(s[n]·0) (`cover_stack`). So neither the trace of the sprout nor the lemma on padding is needed, and index 2^(n+1)−1 is enough for s[n].

The ideas of covers, alignment and σ are hzyhhzy's (`laver-table-results`), named in the header. Definitions and proofs here were written anew from the description in the note; the outside code was not opened.

## Going on

- When `CallsEnd` follows from "every valid tape has a rank" (lane D), one line gives: this statement implies that the standard matrices have no infinite path of expansions.
- Possible next step, not begun: the order type. It needs the comparison of `expand` with the order on matrices, or Goucher's result as a hypothesis.

## Filing

`scratch/build-summary.log` (build; axioms `propext`, `Classical.choice`, `Quot.sound`), `scratch/clash.log`. No root file was changed.

Suggested log paragraph (not entered): **zfc-covers-lean** (25 December 2026, Claude, Opus 5.6) [Lean, no second reader yet]. If no good matrix in parent form has an infinite path of the expansions that Qi's calls carry out, then no good matrix, in particular no standard one, has an infinite path of expansions (`RoadMatrixCovers.expansionsEnd_of_callsEnd`). This replaces the outside lemmas in Lemmas A to C of N:zfc-lower by own proofs.
