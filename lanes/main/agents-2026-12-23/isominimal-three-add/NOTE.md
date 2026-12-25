# isominimal-three-add (lane F, 25 December 2026)

1. Are minimal copies unique in R₃ with addition? **Yes** [Lean, no hypotheses], and in R₂ with addition by the same proof. So Carlson's theorem on isominimal copies holds for order 3 with addition, for finite sets of ordinals closed under summands.
2. `walls3-text/TEXT.md` is brought up to date, with the proof of uniqueness in words.
3. The proof for pure R₃ also holds for the rows one to three inside pure Rₙ, n ≥ 4 [Lean]. Nothing is said on rows k ≥ 4.

Lean: `lean/LogicUnity/CrossRepo/RoadWallsAdd{Unique,UniqueCore}.lean` (new), `RoadWalls3{Unique,UniqueCore}.lean` (own files; now for `n ≥ 3`). Built, axioms propext, Classical.choice, Quot.sound. Rows 33, 35, 36, 37 not touched; no safeguard stop.

## 1. With addition

| Theorem | Content (n = 2 or 3, U finite and closed under summands) |
|---|---|
| `least_add` | U has a pointwise least covering |
| `unique_add` | two minimal coverings of U agree on U |
| `isoCopy_add` | the least covering is an isomorphic copy, for rows and sums, and lies in `sourceCore n true` |
| `minSet_iff` | U is a least set (`MinSet`) if and only if every covering lies above U |

**The test on order 2.** It is not a separate run: the file has n with 2 ≤ n ≤ 3, and order 2 is the case without bad points. For order 2 the result is known (Carlson 2009, Theorem 14.10, over his arithmetic base and with his definition of the relations; the two versions were not compared).

**What changes against the pure proof** (`isominimal-three/NOTE.md`, section 1; in words `walls3-text/TEXT.md`, section 9).

| Pure proof | With addition |
|---|---|
| new places point by point | only for the indecomposable points; the sums follow (`hat`). A relation to a sum has row one. If the sum moves down with a term, betweenness keeps it |
| copies are places in a covering | a copy need not be indecomposable. At the end each place is replaced by the first term of its normal form, which is no larger (`Fr.tidy`) |
| repair: the cone of a bad point r is copied over the places f(x) < g(z) | a sum in the cone can have terms t < r with other places. The statement carried from g(z) to g(r) speaks of all places of these terms (`RoadWallsAddTwo.Cx.Slide`, from N:walls3-additive), used once with the highest places |
| repair needs g(z) ≤ f(r) only for r with z ≤₃ r | because of these terms it needs g(z) ≤ f(x) for *all* x from u on. In the inner use (`Fr.reach`) this can fail if r lies above the last point s₁ with s ≤₁ s₁. So the repair is done there only up to s₁ (the set `E` in `Fr.repair`); the later step uses no more |

The last line is the only place where the pure argument did not carry over as it stood.

Not done: abstract patterns with addition. The theorems are on finite closed sets of ordinals; that every abstract pattern with addition occurs is not shown here.

## 2. The text

Changed in `walls3-text/TEXT.md`: title; section 1 (Theorems 4 and 5 in place of "Not proved: uniqueness"); new sections 9 (uniqueness, whole proof), 10 (the core has gaps, whole proof), 11 (with addition); the old sections 9 and 10 are now 12 (Lean names, extended) and 13 (known and open); one entry in the references. Sections 2 to 8 are unchanged. It is still a draft and was not sent.

**Where the statement of Wilken 2020 is read.** In the chapter itself, *A Glimpse of Σ₃-elementarity* (The Legacy of Kurt Schütte, Springer 2020, pp. 415–441), end of section 21.4, p. 438. The publisher's page could not be downloaded; the library of the project has the chapter from the book, supplied by the user: `projects/inverse/logic-lineages/gunnar-wilken/papers/2020-a-glimpse-of-sigma3-elementarity.pdf`, text in `text/` under the same name. Quoted: the core of R₃ "is not an initial segment of the ordinals", "communicated to the author by Carlson some time ago", "the interval [υ_ω, υ_(ω²)) and Core(R₃) are disjoint". His R₃ has the same definition as ours (p. 422). Carlson's own remark: 2009, section 16, without proof.

For uniqueness in order 3 no search of the literature of its own was made; the text says so.

## 3. The rows one to three in Rₙ

The proof uses only ≤₁, ≤₂, ≤₃, and passes statements along ≤₁ and ≤₂. So `RoadWalls3Unique.least` now has `presents (· ≤ n)` with `3 ≤ n`; the proofs did not change. `pattern_least_rows`: a pattern of order 3 has one and the same least covering for these three rows in every pure Rₙ, n ≥ 3; it lies below `coreBoundN 3` and adds no relation of these rows. This does not touch the question of row 37.

## 4. Open

- Which ordinals below the core bound are missing in the core.
- Abstract patterns of order 3 with addition: does each one occur?
- Wilken's interval in Lean.

`texts.py` (not applied): five replacements in the pages, and the log paragraph.
