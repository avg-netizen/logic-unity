# Stage 3: patterns of points with order and sums

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-measure-calculus-3`. Continues `../measure-calculus-2/NOTE.md`, part 2. No existing module and not ROADMAP.md was changed.

**Status.** All infinite index orders carry the same patterns, for every regular uncountable θ, and occurrence is decided by a primitive recursive program, also along finite orders. A least copy fails as soon as sums are allowed, already for three points and natural numbers. The list of minimal copies along ω is finite and primitive recursive. Sums cannot be left out of `recover_plus`.

Modules, prefix `RoadCrossRootMainMeasPat`: `Lin`, `Tab`, `Pt`, `Press`, `Low`, `Prog`; namespace `LogicUnity.CrossRepo.MainMeasPat`. Official build passed (`scratch/build-summary-1.log`, `scratch/build-summary-2.log`). Audit `scratch/AxPat.lean`: 301 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, weak or missing, first

- **No least copy.** Take three points x < y < z that are not closed, with no sum among them, and all facts fixed. (2,3,7), (2,5,6) and (3,4,5) are copies, every copy lies above one of them, and no copy lies below all (`three_low`, `three_no_least`). This holds along every index order, even the empty one, so seeds have nothing to do with it. Positive facts alone fail too: y < x, u + v = x (`positive_no_least`).
- **The list of minimal copies does not replace leastness.** By decision 3 in ROADMAP.md it is the second score. Here leastness in the form "unique least copy" is refuted for patterns with sums.
- **The programs cannot be run as they stand.** They search all tuples of names up to a bound that is a tower of multiplications: the bound for one entry of a vector of length 0 already has more than 200 digits. They prove computability. The evaluated examples below search small sets of candidates given by hand.
- **The same patterns along all infinite orders is an expected result:** only finitely many exponents occur in a pattern, and only their order and kind count. The work is in the bounds, which are needed for the programs.
- **Which facts are not covered:** the maps x ↦ x·ω^(ω^j), and moving maps together with sums. Minimal copies are treated along ω only; for longer well-orders neither a bound nor finiteness is proved here.
- **No large cardinal is used.**

## 2. What a pattern is

Points x₀, …, xₙ₋₁ of an iterate, and four kinds of facts (`Ft`): x_a < x_b; x_a + x_b = x_c; x_a is closed; x_a = 1. Closed means: no smaller point is moved to x_a or past it by a map x ↦ x·ω^(ω^j); these points are 0, 1 and the seeds.

These facts count because they are the ones asked for, with 1 added. The point 1 is added because closed points alone do not tell 1 from a seed (`MainMeasSum.bottom_map`). Equality and "= 0" need no fact of their own: x = y is "neither smaller", x = 0 is x + x = x.

Facts are signed: a pattern is a finite list of facts, each required to be true or required to be false (`Copy`). A list may be incomplete. Positive patterns are the lists with sign "true" only. The theorems on copies hold for every property that depends on the facts only (`Fact`), so for both readings.

## 3. Occurrence [Lean, `Press`, `Prog`]

| Theorem | Statement |
|---|---|
| `same_patterns` | n points along any order have a copy with exactly the same facts along every order with at least n elements, also for another θ |
| `same_infinite` | **all infinite index orders carry the same patterns** |
| `seeds_needed` | the bound n is sharp: the facts of the first n seeds need n elements |
| `occurs_iff`, `occurs_iff_infinite`, `occurs_primrec` | a primitive recursive test for occurrence along ω, equivalently along any infinite order |
| `occursFin_iff`, `occursFin_primrec` | the same along an order with m elements, m as input |

So a pattern of n points tells two index orders apart only if one of them has fewer than n elements.

## 4. Least and minimal copies [Lean, `Low`, `Press`, `Prog`]

| Theorem | Statement |
|---|---|
| `least_without_sums` | signed facts without sums: a least copy along every well-order that carries a copy (the pointwise minimum of two copies is a copy) |
| `three_low`, `three_no_least`, `positive_no_least` | with sums there is none in general |
| `press` | along ω, below every tuple lies one with the same facts from a finite set that depends only on n |
| `minimal_finite` | so there are finitely many minimal copies, and one below each copy |
| `minCopies_iff`, `minCopies_primrec` | their list is a primitive recursive function of the pattern |

The bounds of `press`, for n points: at most 2(n² + n³ + n) different exponents, each seed i + j or j with i < n and j at most that number, and coefficients at most `vb n`.

## 5. How the proof goes

1. Write the n points as one table: rows (exponent, vector of n coefficients), exponents decreasing (`exists_table`).
2. Order, sums and shape are read by a finite automaton that sees the vectors only (`lt_run`, `sum_run`, `size_run`). Its states only go up, so all but 2(n² + n³ + n) rows can be dropped (`thin`).
3. A step depends only on the comparisons of v_a + v_b with v_c and of entries with 0 and 1. Below each vector there is a bounded one with the same comparisons (`small_vec`): a system of linear equations in natural numbers has only sums of bounded solutions, by induction on the number of equations (`gens`).
4. Give the rows the lowest exponents in turn; a new seed only for a row that carries a closed point (`gr_spec`).

Every step makes the points smaller or leaves them.

## 6. Sums in the recovery theorem [Lean, `Low`]

`sums_needed`: a map of the iterate into itself, along any order, that keeps the order, all maps x ↦ x·ω^(ω^j), 1, all seeds and the closed points, and is not a shift. It adds 1 to every natural number from 2 on. So in `recover_plus` each of the four conditions is needed, also for maps that keep the order.

## 7. Evaluated examples

`scratch/SanityPat.lean`: the minimal copies of the three points among natural numbers up to 8 are (3,4,5), (2,5,6), (2,3,7), as proved. For y < x, u + v = x the minimal copies up to 3 are (y,x,u,v) = (0,1,1,0), (0,1,0,1). The true facts of (seed 0, seed 1, seed 0 + seed 0, seed 1 + seed 0) are listed. (seed 5·ω + 3, 4) and (ω + 2, 3) have the same facts.

[computation] A search through natural numbers up to 24 found, among the 17 complete patterns of three increasing numbers that occur there, exactly this one without a least copy; and 12 of 78 patterns of four numbers. This concerns copies in that range only.

## 8. Kernel check

`leanchecker` through `tools/bigrun.sh`: all six modules exit 0, peak 2625 MB (`scratch/kernel.log`, `scratch/kernel2.log`). The exit 1 in the first log is the run on `Low` and `Prog` before `Prog` was built; the second log is its repetition.

## 9. For the roadmap

- Row "One measure", Has: "patterns of points with order, sums, closed points and 1: the same along all infinite index orders (`same_infinite`), decided by a primitive recursive test (`occurs_iff`, `occursFin_iff`); finite computable list of minimal copies along ω (`minCopies_iff`) [Lean]".
- Same row: "a least copy exists without sums (`least_without_sums`) and fails with sums, for three points (`three_no_least`) [Lean]".
- Recovery: "all four conditions of `recover_plus` are needed (`raise_map`, `bottom_map`, `later_map`, `sums_needed`)".
- Lacks: "facts about x ↦ x·ω^(ω^j); moving maps together with sums; a structure with membership".
- Corrected on 23 December, after audit 26: leastness needs neither another order than the pointwise one nor patterns without sums. A third way are patterns closed under decomposition: every nonzero point is, by facts of the pattern, a sum of indecomposable points of the pattern, and the order of these is decided. They have a least copy along every well-order that carries a copy, with sums (`least_full` in `measure-calculus-4`). `three` is not closed in this sense, and `Ft` cannot say "indecomposable".

## 10. Next

Add the facts x·ω^(ω^j) = y to the patterns. The exponents then carry sums e + ω^j of their own, so step 4 above no longer applies, and the lowest exponents are not free. Questions: do all infinite orders still carry the same patterns, and is the list of minimal copies along ω still finite and computable? With these facts the patterns would contain everything that `recover_plus` needs.
