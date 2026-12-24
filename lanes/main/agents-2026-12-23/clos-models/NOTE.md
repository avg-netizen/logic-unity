# clos-models: least copies of closed sets in every model of RCA₀

24 December 2026 · Claude (Opus 5.6), subagent · Grades: [Lean] = in a library module, [hand] = argued only.
Reverse mathematics only; nothing here is about independence or consistency strength. Not audited, no search for prior work.

## 1. Result

In every model of RCA₀ in the sense of `RoadWeakBaseModel` (numbers possibly nonstandard, finite sequences coded inside the model) [Lean]:

- **Each pattern with a copy along a well-order has a least copy** (`least_copy`). This is a part of the level `clos`, now proved in RCA₀ itself.
- **One function that maps every pattern to its least copy, along every well-order, exists if and only if Σ⁰₁ comprehension holds**, that is ACA₀ (`ca_iff_clos`).
- For ℕ with all sets the coded names, order, relations, copies and patterns are the ones of the modules `MeasStr*` (`Std.pat_true`, `Std.copN_true`).

## 2. Weak or missing

1. **Patterns are given by a realization**, a code y of an increasing closed tuple of names over the numbers of the model, not by finite data with the list of axioms `Ax`. That each D with `Ax D` has such a y is [Lean] on ℕ only (`occ_nor`); inside a model it is [hand] (core `core_real`).
2. **Not all parts of the level are formal.** Inside a model there is no proof of: representation (every finite set of names lies in a closed one, `core_cov`), uniqueness, occurrence with the number `sdN`, recovery of the shifts, comparison by one program, agreement of two orders. So "all parts of the level are provable in RCA₀" stays [hand], except for the least copies and the facts of section 5.
3. The equivalences of the other two rows of `closed-strength` stay [hand]: minimal elements of sets of copies with BΣ⁰₂, WO(N(X)) with ACA₀.
4. Least copies are proved for well-orders of the model, not for all good orders (first m elements for each m).
5. "In every model" is provability only by the completeness theorem, which is not proved here. The classes of formulas are given by clauses, not by a syntax. The only models given as examples are two ω-models; for them "RCA₀ proves" says little, and no nonstandard model is constructed.
6. The agreement with the old definitions (point 3 of section 1) is for ℕ with all sets. In other models the definitions can only be read. `ClosFun` itself has no restatement in the old terms; it is put together from `Pat`, `Cop` and the pointwise order, each of which has one.
7. ACA₀ is taken as `SigmaCA`: {x : P x} is a set of the model for each Σ⁰₁ P with parameters. That this gives comprehension for all arithmetical formulas is the usual iteration; here it is proved for one more number quantifier at a time (`all_sig0`, `ex_sig0`), not as a scheme.

## 3. Why this statement

| Candidate | Worth | Effort |
|---|---|---|
| **one function ⇔ ACA₀** (chosen) | the only strong statement about the notions of the level itself (pattern, copy, least copy); its proof contains "each pattern has a least copy" in RCA₀, so it covers an upper bound of the level and an equivalence above it | sequences, recursion, names, sums, copies, renaming |
| minimal elements ⇔ BΣ⁰₂ | speaks of arbitrary sets of copies, not a part of the level | the same tools, and in addition pigeonhole inside the model |
| WO(N(X)) ⇔ ACA₀ | known, measures the notation only | exponentiation of orders; little about copies |
| uniqueness and occurrence along every linear order | a part of the level, but without strength | the same tools; needs `Ax` inside the model |

## 4. Definitions (exact)

All in `LogicUnity.CrossRepo.WeakBase`, for a model 𝔐 with `RCA0 𝔐`. A sequence s has a length `len s` and entries `ent s i` (β-function, least code, `IsSeq`).

- `Lin D L`: D and L are sets of the model, L is a linear order on D. `WO D L`: also no function of the model descends.
- Term: pair (o, u), o = 0 (no seed) or o = x+1 with x ∈ D, u a nonincreasing sequence of numbers. Name: a nonincreasing sequence of terms. `NmD D L` is the set of names, `NmL L` its order (lexicographic).
- `AddR`: sum of names, by cutting the terms below the head of the second. `TimesR a m c`: m is the mark j and c is a times the mark. `ClP`, `One`, `IsM`, `Nxt`, "length 1": closed point, 1, mark, consecutive marks, indecomposable.
- `Same L₀ L n y c`: the first n entries of y and c have the same seven relations. `Closed n y`: 0 and 1 occur; with a sum also its first part and its last term; with t·j also t and the mark j.
- `Pat D L y`: y is an increasing closed tuple of names. `Cop L₀ D L y c`: c is an increasing tuple of names over D of the same length, with the same relations as y. `LeastCop`: a copy that is pointwise ≤ every copy.
- `ClosFun`: for each `WO D L` there is a function f of the model such that, for every pattern y over the numbers with a copy over D, f(y) is the least copy of y.
- `SigmaCA`: see 2.7.

## 5. Theorems

| Module | Lines | Content |
|---|---|---|
| `RoadWeakBaseClosSeq` | 499 | Chinese remainder theorem `crt`; sequences; **finite choice** `exists_seq` (for each n, also nonstandard) |
| `RoadWeakBaseClosRec` | 290 | **primitive recursion** `rec_ex`, `rec_fun`; `SigmaCA` ⇔ ranges of injective functions are sets (`ca_iff_ranges`); well-orders |
| `RoadWeakBaseClosFirst` | 224 | a well-order with m elements has first m elements (`first_tuple`); one function for all m ⇔ ACA₀ (`ca_iff_first`) |
| `RoadWeakBaseClosName` | 287 | names over a linear order are a linear order (`names_lin`); the sum respects renaming |
| `RoadWeakBaseClosCopy` | 320 | relations, patterns, copies |
| `RoadWeakBaseClosRen` | 189 | **a copy is a renaming of seeds and marks** (`copy_ren`), each admissible renaming gives a copy (`ren_copy`), larger seeds and marks give a larger copy (`ren_le`) |
| `RoadWeakBaseClosLeast` | 255 | `least_copy`, `LeastCop.unique` |
| `RoadWeakBaseClosMain` | 242 | `ca_iff_clos` |
| `RoadWeakBaseClosStd` | 211 | on ℕ: codes and lists; order, cut and sum agree |
| `RoadWeakBaseClosTrue` | 548 | on ℕ: every name has a code and the codes are the elements of `NmD` (`Cod.dom_iff`), order (`Cod.order`), `cop_true`, `copN_true`, `pat_true` |

`copy_ren`, `ren_copy`, `names_lin` hold along every linear order of the model; only `least_copy` uses a well-order.

## 6. Which part of the hand proof is formal now

| Step in `closed-strength` | Now |
|---|---|
| section 4, "least copies in RCA₀": first m elements by stages | [Lean], by another argument: minimize only the last element, exchange (`first_tuple`) |
| `rx_least`: the least copy has the first seeds and smallest marks | [Lean] (`least_seeds`, `least_marks`, `least_copy`) |
| `core_mono`, `core_seed` | [Lean] (`copy_ren`, `ren_le`) |
| `core_ren` | [Lean] in the form `ren_copy` |
| first half of `core_cmp`: the order of the names is linear | [Lean] (`names_lin`); the comparing program is not |
| section 5, one function ⇔ ACA₀, both directions | [Lean] (`ca_iff_clos`); the equivalence with ranges, there recalled, is proved too |
| `core_cov`, `core_real`, `core_least` for data D, `core_rec` | [hand] |
| rows BΣ⁰₂ and WO(N(X)) | [hand] |

No step of the hand proof turned out wrong.

## 7. The definition of a model

It is suitable; nothing had to be added. Primitive recursion is not among its axioms but follows from them (`rec_fun`: β-function and Σ⁰₁ induction). The one inconvenience is that the side conditions "this is a bounded formula" are proved by clauses; a small tactic `bdd` does most of them.

## 8. Cost, and use for the finite proof

2 306 lines for sections 1 to 8 of the table, 759 for the agreement on ℕ. Sequences and recursion took 789 lines (with ACA₀ and well-orders), not the "several thousand" that `weak-base/NOTE.md`, section 3, expected for rows 5 and 6; exponentiation is not among them, it follows from `rec_fun` when needed.

For `finite-proof-second/PROOF.md`, by the modules of `weak-base/NOTE.md`, section 6:

- usable as they stand: `ClosSeq`, `ClosRec`; from `ClosName` the lexicographic order (`lex_lin`), the nonincreasing sequences (`Pw`), renaming of sequences;
- a pattern to copy: the sum `AddR` for module 2 (notations), and `ClosStd` for module 10 (agreement on ℕ);
- **not covered**: codes of trees and terms of unbounded depth (names have depth two), recursion on such codes, comparator with fuel, parser, L1, L2. These remain by far the larger part. So the argument for a separate project with `revmat` is weaker for the base and unchanged for the rest.

## 9. Checks

Official build of the ten modules: exit 0, no warning in them (`scratch/build-summary.log`). All 566 declarations use only propext, Classical.choice, Quot.sound (`scratch/Ax.log`, with the statements printed). Kernel replay: `scratch/kernel.log`. Drafts and their logs are in `scratch/`.

## 10. Suggested text

**ROADMAP.md, row "3. One measure: calculi".** Old: "all of it provable in RCA₀ [hand, N:closed-strength]". New:

> all of it provable in RCA₀ [hand, N:closed-strength; least copies in every model of RCA₀ in Lean, not audited, N:clos-models]

**ROADMAP-DETAILS.md, "Strength of the level of closed sets", second paragraph.** Old: "weaker theories were not examined, and formal proofs in RCA₀ are missing." New:

> weaker theories were not examined. **In every model of RCA₀, numbers possibly nonstandard** [Lean, ten modules `RoadWeakBaseClos*`, not audited; `lanes/main/agents-2026-12-23/clos-models/NOTE.md`]: a copy is a renaming of its seeds and marks and grows with them, along every linear order (`copy_ren`, `ren_copy`, `ren_le`); along a well-order each pattern with a copy has a least one (`least_copy`); one function to all least copies exists for every well-order iff Σ⁰₁ comprehension holds (`ca_iff_clos`). Patterns are given there by a closed tuple of names, not by data with `Ax`. On ℕ the coded notions are the usual ones (`pat_true`, `copN_true`). Still by hand: `Ax` inside a model, representation, uniqueness, occurrence, recovery, comparison, agreement, and the equivalences with BΣ⁰₂ and for WO(N(X)). "In every model" is provability by the completeness theorem, not proved here.

**ROADMAP-DETAILS.md, "Toward a proof in Lean".** After "the codes, L1 and L2 inside a model are open and are by far the larger part." add:

> Finite sequences and primitive recursion inside a model are proved since 24 December (`RoadWeakBaseClosSeq`, `RoadWeakBaseClosRec`, 789 lines) [Lean, not audited]; trees of unbounded depth as codes are not.

**lanes/main/stage-3/STATE.md.** Old: "The strength over RCA₀ is by hand (`closed-strength`, second reading in `stage3-page-2`)." New:

> The strength over RCA₀ is by hand (`closed-strength`, second reading in `stage3-page-2`), except least copies and "one function ⇔ ACA₀", which are proved in every model of RCA₀ (`clos-models`).
