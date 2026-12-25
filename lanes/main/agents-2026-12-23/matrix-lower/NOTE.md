# matrix-lower: the patterns of order N reach the standard Bashicu matrices with N rows [Lean]

Not covered: nothing is said about the size of either side, and no upper bound is given. No outside claim is used.
Earlier work, found on 25 December: koteitan proved in Lean in September 2026, for every number of rows, that expansion of standard matrices ends, with labels in Carlson's R_N (github.com/koteitan/bms-elem-pattern); the map from matrices to patterns is there too. The bound for the order types was not found elsewhere (N:novelty-search).
That the standard matrices here are Hunter's (closure of all (0…0)(1…1), restricted to at most N rows) is not proved
in Lean; here they are the closure under expansion of the chains (0…0)(1…1)…(k…k) with N rows.

Modules in `lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.PatMat`, built here officially; axioms
propext, Classical.choice, Quot.sound.

| Theorem | Module | Statement |
|---|---|---|
| `type_std_le` | `RoadPatMatVal` | for every N: order type of the standard matrices with N rows ≤ `canonicalAnswer N` |
| `lt_wf` | `RoadPatMatVal` | expansion ends for all matrices with N rows (standard or not), for all choices of the n in A[n] |
| `stdLt_wo` | `RoadPatMatVal` | the standard matrices with N rows are well-ordered |
| `std_lt_iff` (B) | `RoadPatMatStd` | on them the order by expansion is the lexicographic one |
| `cov_expand` | `RoadPatMatVal` | in every presentation (pure or additive) that admits the rows 1, …, N: a covering of A with last value β gives one of A[n] below β |
| `val_isLeast`, `val_lt` | `RoadPatMatVal` | `val A` is the least strict bound of the coverings of A in the pure rows; A reached from B by expansion gives `val A < val B` |
| `reflect` | `RoadPatMatRefl` | for `R n α β`, α < β, finitely many x < α ≤ y < β: y′ with x < y′ < α, same order, all rows from x to y and inside y kept, and `R m y β` gives `R m y′ α` for 1 ≤ m < n |
| `CP_iff` | `RoadPatMatRefl` | the formula with m blocks that expresses `R m · L` inside L is correct in α and β for 1 ≤ m < n |
| `anc_iff_transGen` (B) | `RoadPatMatAnc` | the ancestors here are Hunter's (transitive closure of the parent) |
| `copy_within`, `copy_left`, `copy_far`, `copy_cross`, `copy_root` (B) | `RoadPatMatCopy` | relations after an expansion (from Hunter, Lemma 2.5) |

Definitions: `RoadPatMatDef`, BM4 as in Hunter (arXiv 2307.04606v3, Def. 1.1). [computation] They agree with the program
of `patterns-matrices` on 731 relation tables and 2193 expansions (1 to 4 rows, at most 9 columns; with repetitions).

The hand proof in `../patterns-matrices/NOTE.md`, section 4, went through without a change of its steps.

For an upper bound: `val` has the form it needs (least coverings). Open are: `val (expand A n)` cofinal below `val A`,
and that every pattern of order N lies below some matrix. Neither was tried here.
