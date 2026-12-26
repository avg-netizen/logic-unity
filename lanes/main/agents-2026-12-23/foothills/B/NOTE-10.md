# Foothills B, tenth round: two points of reach are enough

Lane B, 26 December 2026. No safeguard stop. General systems only, one row of letters, no tapes. Read with `NOTE-9.md`; kind = jump − 1.

## Verdict

1. **Proved [Lean], all jumps: a bound m ≥ 2 on the reach is as good as no bound.** If each kind has a bound that is 0 or at least 2, then each word 0 N, N ≥ 2, has the same rank as in the system where the kinds with bound 0 stop at the parent and all others have no bound. Module `RoadFootTwoAll`: `start_rank`, `start_rank'`.
2. **So my ladder for finite m was wrong for m ≥ 2** (`NOTE-6.md`, `NOTE-7.md`; marked there). There are three cases only. With one bound m for all kinds, sizes from the source or computed as stated:

| m | 0 3 | Ceiling |
|---|---|---|
| 0 | φ₂(0) [computed] | φ_ω(0) [computed] |
| 1 | Γ₀ [Lean] | small Veblen ordinal [computed] |
| ≥ 2, finite or not | ψ₀(Ω₂), Bachmann–Howard | ψ₀(Ω_ω) |

   In the last line "the same as without a bound" is Lean; the ordinals of that case are from the source.
3. **Lane D found the case of jumps ≤ 2 independently**, by a code of words and tests (`../R/FOR-B.md`), and conjectured the general case. My first proof for jumps ≤ 2 (`RoadFootTwoEnough`) was finished before I read it.

Termination is not a hypothesis any more (`RoadFootReachEnds` of lane D).

## 1. What is in `RoadFootTwoAll`

* `rank_le`: a word w without a bound has at most the rank of each w′ with `E w w′`, for bounds as above. `image`: each w has such a w′.
* `start_rank'`: the theorem above. `start_same`: two such bounds that are 0 on the same kinds give the same rank.
* `start_less`: less reach, no greater rank, for the words 0 N, if the greater bounds are 0 or at least 2; the smaller ones are arbitrary.
* `count_two`: **only the number of kinds with a bound ≥ 2 counts**, if the others stop at the parent. This is `count` of `NOTE-8.md` with "at least 2" in place of "no bound", for all words.

## 2. The reason

A leaf of kind i stands far up, … p₁(p₂(p₃(… leaf))), all points of kind ≥ i, above a point g of smaller kind. With m = 2 it does not reach g.

1. **A point behind p₃** (of the kind of p₃), made a leaf and lowered to kind i, stands directly in p₂. It passes p₂ and p₁ and reaches g. So it can put a part Y of the ground, as large as one likes, behind p₃: p₂(p₃(…) Y).
2. A spare leaf of kind 0 copies p₂: p₂(p₃(…) Y) p₂(p₃(…)). In the copy take everything behind p₃ away. Now **Y stands two points below** a leaf directly in p₃.
3. If there is a p₄ in p₃, the point behind it is such a leaf. It passes p₃ and p₂ and finds Y beside p₂. So it puts Y behind p₄. And so on, one point up each time, to the leaf in question.
4. On the way all that stood behind p₁, p₂, p₃, … was lost. One spare leaf of kind 0 gives it back: X 0 in a point p becomes p(X) p(X) p(X), that is, p(X) with a point behind it and a new spare leaf.

*The order.* `E w w′`: behind each point of w there stands in w′ another point of the same kind, with any contents; other points may be inserted; contents may stand above new points of at least their kind (these also with a point behind them). No sums and no ranks occur, only calls. That is why kinds ≥ 2 make no difficulty: the inserted points that stopped the proof of `NOTE-9.md`, section 4, have now their own points behind them.

*Why 1 is not enough:* in step 3 the leaf in p₄ has to pass p₃ **and** p₂. With m = 1 it stops at p₂ and does not find Y. This agrees with Γ₀ for m = 1.

## 3. A formula for single words, jumps ≤ 2, m ≥ 2 [computed]

`scratch/late.py`. The mistake was to cut a number v deep inside off at its place. It is the value of the contents of p₁ *with everything that follows*:
* C the contents of the m-th point above g, and U the last child of kind 1 in C with a leaf of kind 1 at the end of its contents. Seen from p₁, C has an exponent E of cofinality Ω.
* Behind U only points of kind 0: E with v in place of the last Ω, v the value of the contents of p₁ with all of C.
* Behind U a leaf of kind 1: the full E. This leaf turns v into Ω.

| Start 0 3 | Words | Order wrong | Terms below a word | Not a value in the list |
|---|---|---|---|---|
| m = 2, length ≤ 9 | 40,865 | 0 | | |
| m = 3, length ≤ 9 | 40,882 | 0 | | |
| m = 2, ≤ 7, below 0 2 4 6 5 | 2,112 | 0 | 2,111 (≤ 7 signs) | 0 |
| m = 2, ≤ 8, below 0 2 4 6 8 6 | 9,321 | 0 | 2,299 (≤ 7 signs) | 0 |
| m = 2, ≤ 9, below 0 2 4 6 8 10 8 | 40,254 | 0 | 9,653 (≤ 8 signs) | 1, reached by calls |

*Which formulas are excluded:* every one in which the rank of 0 3, or the ceiling, has one storey more for each m. Not written for jumps ≥ 3.

## 4. What this changes elsewhere

* **Dictionary of lane D** (`../R/NOTE.md`, section 5): "height m" for m ≥ 2 has no words here. Bounds ≥ 2 count as unlimited.
* **Outpost 20** (K unlimited kinds, the others with positive finite bounds, ceiling below ψ₀(Ω_(K+2))?): *no*, if all the others have a bound ≥ 2; then the ceiling is ψ₀(Ω_ω). If bounds 1 occur among them, nothing is proved.
* **Outpost 19, rest** (lifting for arbitrary words, m ≥ 2, jumps ≥ 3; smallest case 0 4 2 5 7 against 0 4 2 4 7 9): still open. The words 0 N no longer need it.

## Open

* **22.** Kinds with the bound 1 beside unlimited ones: the only place where steps between ψ₀(Ω_K) and ψ₀(Ω_(K+1)) can still come from. Computed for unlimited kinds 1, …, K below those with bound 1; not for other places.

**Weak points.** The Lean modules speak of forests; that their calls are the calls on words was checked by program (`NOTE-7.md`, `NOTE-8.md`), not proved. Section 3 is computed on small words. I did not look for the statement in print.
