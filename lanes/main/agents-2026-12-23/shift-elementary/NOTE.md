# Which shifts between iterates are elementary, and what the patterns decide

23 December 2026, Claude lane (Opus 5.6). Grades: [Lean] is in a library module, [computation] was run, [hand] is argued here only, [open] is not known to me. No existing module and not ROADMAP.md is changed. Not audited.

N(X) is the iterate of (order, addition) on a regular uncountable θ along the linear order X, as a structure for the first-order language `fl` of `fin`: x < y, x + y = z, "closed", x = 1, "indecomposable", x·m = y for a mark m, "mark", "consecutive marks". Existential formulas are those of Mathlib (`IsExistential`), with equality and negation.

## 1. Result

| Question | Answer | Where | Grade |
|---|---|---|---|
| Existential sentences | false in all N(X), or true exactly when X has at least k elements, for one finite k; the same for all θ and all linear orders | `ex_level` | [Lean] |
| Decided by patterns | D has a copy iff it is part of a pattern that satisfies `Ax` and fits | `dat_ax` | [Lean] |
| Decided by a program | yes, with the number of indices as an input | `satN_primrec`, `sat_fin`, `sat_inf` | [Lean] |
| Shift N(X) → N(Y), existential formulas with parameters | preserved iff each new index is a limit of old ones, from below or from above | `she_iff` | [Lean] |
| The same for one finite tuple p | iff no gap between the seeds of p is smaller in X than in Y | `tup_iff` | [Lean], well-orders |
| i ≤₁ j and j ≤₁ ∞ | iff the first of the two is a limit place | `le1_iff`, `le1T_iff` | [Lean] |
| All first-order formulas | **not** governed by the weak monadic theory of X: arithmetic is definable in every N(X), also for X empty | `arith` | [Lean] |

## 2. Weak points

1. **The expected answer to question 4 is wrong.** The first-order theory of N(X) is undecidable for every X (section 6). The step from `arith` to "undecidable" is [hand], but standard.
2. **The main theorem `she_iff` does not use the patterns.** It uses names and finite support only. The patterns are used in `dat_ax` and in one direction of `tup_iff`.
3. **The relation ≤₁ on the seeds is trivial compared with Carlson's.** i ≤₁ j does not depend on j. It only separates limit places from the others. In Carlson's structure the relation carries the strength; here it carries none.
4. The program for sentences runs through `minY`, the minimal copies of `fin`, not through `Ax`. `dat_ax` alone gives only a search for a positive answer: I have no bound for the size of the closed pattern E in terms of D. `minY` is primitive recursive and far too large to run.
5. The program works on patterns, that is, on conjunctions of signed facts. That each existential sentence is a finite disjunction of these is the usual normal form [hand].
6. `tup_iff` is proved for well-orders X, Y, because the closed sets are. Its direction "enough room implies preserved" (`gap_suff`) holds for all linear orders.
7. "Below the seed j" is treated as the iterate along the indices below j; `below_iff` proves that these are the same points.
8. Order, sums and marks only; no functions F, no moving maps. Nothing on consistency strength.

## 3. Sentences

Truth uses only finitely many indices (`fin_supp`), and a finite order moves into every order with as many elements. So a sentence that is true somewhere has a least number k (`ex_level`), and all infinite X agree. For finite X the count is that of `wkl_occurs`: `dat_ax` says that D is true along X iff some E ⊇ D with `Ax E` has at most |X| closed places after 1.

## 4. Shifts

Let σ : X → Y be increasing. `Cut σ` says: for every y in Y that is not a value of σ, either the indices of X below y are nonempty and have no last one, or the indices of X above y are nonempty and have no first one.

**`she_iff`**: the shift along σ keeps the truth of all existential formulas with parameters, in both directions, iff `Cut σ`. This holds for all linear orders, and the two iterates may belong to different θ. One formula with one quantifier and two parameters already decides it (`gapF`: there is a seed z with p < z and z < q, or no upper bound is asked).

- For well-orders the second case cannot occur. So the condition is: below each new index the old ones are nonempty and have no last one [hand, one line].
- Initial parts (`she_initial`): X a proper initial part of Y is elementary for existential formulas iff X is nonempty and has no last element. For ordinals: iff X is a limit.
- In terms of gaps: every gap of X that receives a new index must be infinite. A gap includes the part before the first and after the last point.

**`tup_iff`**, for finitely many points p: let A = `Sp p` be the seeds in the least closed set around p, a finite set (`sp_fin`). The points and their shifts satisfy the same existential formulas iff for each gap of A the number of indices of X in it is at least the number of indices of Y, where infinite counts as enough. That is a finite condition: at most |A| + 1 gaps.

*Proof.* Enough room: the witnesses use a finite set B of indices of Y; move B into X with A fixed, gap by gap (`ex_gap`). Conversely, take n indices of Y in a gap, and the least closed set around the shifted p and these seeds. Its pattern, with p at its places, is one existential formula (`copy_formula`). A copy along X with p at the same places is fixed on the closed set around p (`fix_cl`, by the uniqueness of last cuts and factorings). So it has the seeds of A in their places, and n new seeds in the gap.

## 5. Seeds

For i < j in Y: the part of N(Y) below the seed i is elementary for existential formulas in the part below the seed j iff i is not the first index and has no predecessor (`le1_iff`). The same for j in the whole of N(Y) (`le1T_iff`). For Y an ordinal this says that i is a limit ordinal (`lim_ordinal`). So it is decidable from the place of i alone, for every notation in which limits are recognizable. Along ω no seed has the property.

## 6. All first-order formulas

**Why the weak monadic theory is not enough.** A point is a finite list of components, and one component can hold two numbers: the product of the marks number k and l, for l ≤ k. "c is a component of x" is an existential formula (`Comp`, `comp_iff`). So one point stores an arbitrary finite set of pairs (`code_pairs`), and a quantifier over points is a quantifier over finite relations. Then the graphs of + and · on the marks are definable, by tables (`arith`, the same formulas for all X). [Lean]

**What follows** [hand]:
- The theory of (ℕ, +, ·) is reducible to the theory of N(X), for every X, also X = ∅. So all these theories are undecidable, by Church's theorem on arithmetic.
- If X has a computable copy, N(X) has one too, by normal names. Then its theory is reducible to that of (ℕ, +, ·). So for X finite or ω the two have the same degree.
- The existential theory is decidable, the full theory is not. I did not look for the exact number of quantifiers in between.

**What replaces the weak monadic theory** [hand, sketch]. Finite sets of pairs (seed, number) are stored in single points as well (`code_seeds`, Lean). With numbers as labels, finite relations of any arity on X are coded. So N(X) and HF(X), the hereditarily finite sets over the ordered set X, interpret each other, uniformly in X and compatibly with the shifts: names and their arithmetic are computable, hence definable in HF(X); hereditarily finite sets are finite labelled graphs, which are stored in points. Hence the shift N(X) → N(Y) is elementary for all formulas iff HF(X) is an elementary part of HF(Y).

- Not every shift that is elementary for existential formulas is elementary: for ω inside ω + 1 the sentence "there is a last seed" changes (`init_not_full`) [Lean].
- There are many that are: the countable α with N(α) elementary in N(ω₁) form a closed unbounded set, by the usual closure argument, because N(ω₁) is the increasing continuous union of the N(α) [hand].
- Which countable ordinals these are, I did not examine. [open]
- With order and sum alone, without products, the reduction to a monadic theory may be right. Not examined. [open]

## 7. Is this a "use in a proof"?

One sentence: **No; the patterns of closed sets are used here to describe existential types in the very iterates from which the calculus was made, so this is an application inside the level, and no statement about anything else is proved by it.**

More exactly: only `dat_ax` and the direction "preserved implies enough room" of `tup_iff` use closed sets, and the second could probably be proved with names alone. What it does give is a part of what decision 7 asks elsewhere: a theorem saying what arbitrary finite tuples of points know.

## 8. Modules

| Module | Content |
|---|---|
| `RoadCrossRootMainMeasSheDef` | `fl`, `Nw`, `shE`, `fin_supp`, `ex_gap`, `gap_suff`, `Cut`, `gapF`, `she_iff` |
| `RoadCrossRootMainBenchSheDef` | `ex_level`, `dat_ax`, `satN`, `copy_formula`, `Sp`, `fix_cl`, `tup_iff`, `below_iff`, `Le1`, `Le1T`, `le1_iff`, `le1T_iff`, `lim_ordinal`, `she_initial` |
| `RoadCrossRootMainBenchSheFull` | `Comp`, `comp_iff`, `code`, `code_pairs`, `code_seeds`, `lastF`, `init_not_full` |
| `RoadCrossRootMainBenchSheArith` | `Df`, `dPlus`, `dTimes`, `plus_iff`, `times_iff`, `arith` |

Official builds with exit 0 (`scratch/build-summary-1.log` to `-4.log`; the last has all four in their final form). `scratch/Ax.lean`, `Ax.log`: 232 declarations, at most `propext`, `Classical.choice`, `Quot.sound`; no clash of names with the other benchmark modules imported there.

## 9. Proposed text for ROADMAP.md

> **Shifts and existential formulas [Lean, not audited].** In the iterates of (order, addition) with marks: an existential sentence is false along all orders or true exactly along those with at least k elements (`ex_level`). The shift along X ⊆ Y keeps existential formulas with parameters if and only if every new index is a limit of old ones from below or above (`she_iff`); for one finite tuple the condition is finite and is read off the least closed set around it (`tup_iff`). The analogue of ≤₁ on seeds holds exactly at limit places, whatever the second seed is (`le1_iff`). All first-order formulas are another matter: arithmetic is definable in every iterate, also along the empty order (`arith`), so the full theory is undecidable [hand] and does not come from the weak monadic theory of X. This is an application inside the level, not a use in a proof. Note: `lanes/main/agents-2026-12-23/shift-elementary/NOTE.md`.
