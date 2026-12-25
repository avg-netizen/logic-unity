# matrix-lower: plan

Goal [Lean]: for N ≥ 1, the order type of the standard Bashicu matrices with N rows is at most `canonicalAnswer N`
(order type of the values of the pure patterns of order N). Hand proof: `../patterns-matrices/NOTE.md`, section 4.
No outside size is used.

Modules in `lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.PatMat`.

| Module | Who | Content |
|---|---|---|
| `RoadPatMatDef` | lead | `Anc`, `Par`, `root`, `Ex`, `expand`, `chain`, `Std`, `Red`, `Lt` (BM4 as in Hunter, Def. 1.1) |
| `RoadPatMatAnc` | B | `Anc a (m+1)` is the transitive closure of `Par a m`; the laws that make `Anc` a pattern; only the columns up to j count |
| `RoadPatMatCopy` | B | relations of `Ex` (from Hunter, Lemma 2.5), with q = r + t·s, s = L − r, from `r < L` and `Par a m₀ r L`: (1) below L as in a; (2) block t+1 to itself implies block t to itself; (3) p < q related to column j of block t+1 is related to column j of block t; (4) column i of block t related (k rows) to column j of block t+1: k ≤ m₀, `Anc a k (r+i) L`, and j = 0 or `Anc a k r (r+j)` |
| `RoadPatMatStd` | B | meaning of `root`; `expand A 0` = A without its last column; `expand A n` is a prefix of `expand A (n+1)`; two standard matrices are comparable; `Lt` is the lexicographic order on them |
| `RoadPatMatRefl` | lead | reflection in every `presents A b R` with rows 1..n in A: from `R n α β`, α < β, finite X < α ≤ Y < β: Y′ with X < Y′ < α, all rows from X to Y and inside Y kept, and `R m y β` gives `R m y′ α` for 1 ≤ m < n |
| `RoadPatMatVal` | lead | coverings of a matrix; a covering of A with last value β gives one of `expand A n` below β; e(A) = value of the pattern of A with an isolated point on top; `Lt A B` gives e(A) < e(B); end theorem; `Lt` well-founded, the standard matrices well-ordered |

Test of the definitions: `scratch/Test.lean` against the program of `patterns-matrices` (`scratch/cmp.cpp`), rows 1 to 4,
at most 9 columns: 731 relation tables and 2193 expansions (with repetitions; 244 different tables), no difference.
