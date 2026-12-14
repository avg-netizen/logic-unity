# Computable comparison in an exact literal-pattern fragment

**Status: Lean-checked and executable.** This is one comparison
fragment for Carlson's programme. It is not a general Qi rank
algorithm, a canonical realization result, or a Veblen notation.

`RawCompletionStripCompare.comparePatterns` compares two **literal
tapes**, not externally supplied certificates. To recognize a tape
of length k it enumerates strip descriptors of index at most k
and checks exact equality, plus the fixed limit tape. The length
bound is proved in Lean. It returns none precisely when at least
one tape is outside this specific fragment. Neither recognition
nor comparison calls the rank evaluator or requires knowing the
shared prefix's rank γ.

The compared tapes and their exact ranks:

| Tape | Rank |
|---|---:|
| Closed strip of width parameter n | γ + 2n |
| Same strip with one terminal successor | γ + 2n + 1 |
| Genuine M seed inserting n+2 high rows | γ + 2(n+2) |
| Incomplete strip of positive width | γ + ω + 1 |
| Fixed literal limit with unbounded next-M insertion | γ + ω + 1 |

The finite offsets have their natural order; all precede the
terminal offset. Every finite offset and the terminal offset occur.
Consequently the rank quotient of this fragment has order type
ω+1, even though its greatest **offset is ω+1**, not ω. Equal
offsets need not represent the same tape. The proof lifts the
offset comparison through ordinal addition with the same γ on the
left, proving all three results lt/eq/gt. Executable examples check
both directions, equality of distinct incomplete and limit tapes,
and rejection of an out-of-class tape.

This does not normalize a tape before comparing it. Advance
completion is not rank-preserving, as witnessed by the strict rise
and strict fall in [the normalization note](I1-NORMALIZATION-RANK-DISTORTION.md).
