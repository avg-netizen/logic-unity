# The standard Bashicu matrices with N rows and Hunter's set (`std-hunter`)

25 December 2026 · Claude (Opus 5.6), subagent (lane B)

**Result.** The two sets are the same. Our `Std N` (closure under expansion of the chains (0…0)(1…1)…(k…k) with N rows, zero rows kept) is, after the zero rows at
the bottom are removed, exactly the part of Hunter's set with at most N rows, with the same order [Lean]. The outside project uses Hunter's set too [by reading].

## 1. Hunter's convention

arXiv 2307.04606v3, Definition 1.1: an array has any number of rows; A[n] = G + B₀ + … + Bₙ "with all rows of zeroes at the bottom removed"; BMS is the closure of all
(0…0)(1…1) with n rows, n ∈ ℕ, under expansion. So n = 0 is allowed: two columns without entries. For example (0)(1)[1] = (0)(0) becomes two empty columns. Hunter's proof
of Lemma 2.3 uses that the start matrix with n + 1 rows, expanded at 1, is the one with n rows.

## 2. In Lean

Modules in `lean/LogicUnity/CrossRepo/`, namespace `LogicUnity.CrossRepo.PatMat`; axioms propext, Classical.choice, Quot.sound; no hypotheses.

| Module | Theorem | Statement |
|---|---|---|
| `RoadPatMatHunRow` | `expand_sm` | Expansion does not see zero rows at the bottom |
| | `seed_expand` | (0…0)(1…1) with N + 1 rows, expanded at n, is (0…0)…(n…n) with N rows, up to a zero row |
| | `std_sm` | Whether a matrix is standard does not depend on the number of zero rows at its bottom |
| `RoadPatMatHun` | `Hun`, `HLt` | Hunter's set and order, by his clauses; `strip` removes the zero rows |
| | `hun_iff` | X ∈ Hunter's set ⟺ X is standard for its own number of rows and has no zero row at the bottom |
| | `hun_rows` | X ∈ Hunter's set with at most N rows ⟺ X = `strip A` for an A in `Std N` (A is unique, `strip_inj`) |
| | `hlt_strip` | `HLt (strip A) (strip B)` ⟺ `Lt A B`, for matrices with N rows |
| | `hun_le_iff` | A member has at most N rows ⟺ it is below (0…0)(1…1) with N + 1 rows |
| `RoadPatMatHunWo` | `stdHun`, `type_hun` | `StdLt N` and the part with at most N rows are isomorphic, so they have the same type |
| | `hunAll_wo` | Hunter's whole set is well-ordered |
| | `type_eq_typein`, `type_mono` | The type for N is the place of (0…0)(1…1) with N + 1 rows in the whole order; it grows strictly with N |
| | `type_all` | The type of the whole set = sup over N of the types of `Std N` |
| | `type_all_le` | The type of the whole set ≤ sup over N of `canonicalAnswer N` |

**The step that is not obvious:** a matrix with few rows may be reached in Hunter's set through matrices with more rows. It gives nothing new. A standard matrix with N + 1
rows and a zero last row cannot begin with (0…0)(1…1), so it lies below this matrix (`Le.of_prefix`), hence below one of its expansions, and these are the chains with N rows
(`std_zero_row`).

## 3. The outside project [by reading of the definitions only, nothing run, no code copied]

Read: `Foundation/BMS/Reference.lean`, `Expansion.lean` (its last part), `Generation.lean`, `WellFoundedness.lean` (the order) in Goucher's project, `RowLimit.lean` in that of hzyhhzy, in the copies
of `../outside-z2/NOTE.md`.

| | There | Here |
|---|---|---|
| Array | list of columns of equal length, no zero row at the bottom | `strip`ped `Arr` |
| m-parent, m-ancestor | last column before it with a smaller entry in row m, for m > 0 among the (m−1)-ancestors; ancestors by repeated parents | `Par`; `Anc`, the same by `anc_iff_transGen` |
| Bad root | parent in the greatest row that has one | `root` (`root_some`, `root_none`) |
| Raised entries, copies | row < m₀, and column 0 of the block or the bad root is an ancestor in this row; raised by i·(last − first) | `Ex` |
| Start | (0…0)(1…1) with h rows, h ≥ 0 | `Hun.seed` |
| One step | an expansion that is different from the matrix | an expansion of a matrix with at least one column; the same, since A[n] ≠ A for A ≠ [] (`expand_lt`) and the empty matrix gives itself |
| `rowLimit h` | order type of the generated matrices with at most h rows, order "one or more steps" | `type (HunLt h)` = `type (StdLt h)` |

So the coding describes the same matrices, and `rowLimit h` is our `type (StdLt h)`. This is a comparison of two texts, not a theorem in Lean.

**What "κ_N ≥ |Π¹_{N−1}-CA₀|" rests on** (κ_N = `canonicalAnswer N`, N ≥ 1; for N = 1 the theory is ACA₀):

1. κ_N ≥ `type (StdLt N)`: ours, in Lean (`type_std_le`).
2. `type (StdLt N)` = `rowLimit N`: ours in Lean up to Hunter's set (`type_hun`); from there the table above, by reading.
3. `rowLimit N` = `pto (N−1)`: outside, in Lean (`BMSBounds.pto_eq_rowLimit`, hzyhhzy, commit `dc3aa065`, on Goucher's project), built and replayed by us, proof not read.
4. `pto (N−1)` = |Π¹_{N−1}-CA₀| in the usual sense: Kreisel's theorem, by hand, from the literature. `pto` asks the theory only for the minimum principle, not for the linearity of the order.

In the same way sup_N κ_N ≥ |Z₂|: `type_all_le`, then the table, then `Z2BM4.z2_eq_bm4` (Goucher), then Kreisel's theorem. Points 2 to 4 are not in our Lean, and nothing there says how large κ_N is from above.
