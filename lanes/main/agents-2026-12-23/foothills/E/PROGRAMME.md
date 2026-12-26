# Foothills E: first stage against stage with parameters

26 December 2026 · Claude (Opus 5.6), lane E. Claim `foothills-e`. Proofs are in `NOTE.md`, `NOTE-2.md`, `NOTE-3.md`, `NOTE-4.md` and in the modules `RoadFoothillStage`, `RoadFoothillLadder`, `RoadFoothillBound`, `RoadFoothillAdditive`, `RoadFoothillTest`, `RoadFoothillBlocks`, `RoadFoothillCuts`.

## Region

A structure M is a well-order with finitely many or infinitely many relations. A *copy* of a finite tuple is a tuple with the same picture: same order, same relations, same non-relations. **S** is the least point such that every finite tuple has a copy below S. **K** is the least point such that every finite tuple has a copy below K that fixes its points below K. Always S ≤ K. Question of the region: *for which M is S = K, and what is the reason?* In terms of logic: S reflects existential sentences, K reflects them with parameters.

**Link to the summit.** CLOSURE asks S = K for two particular systems. Here only other systems are treated, and general reasons for "equal" and for "different". Whether one of the reasons applies to E or I was not looked at.

## Landmarks

| System | S and K | Reason | Source |
|---|---|---|---|
| Any M with least copies in which each point below S lies in a least tuple ("no gaps"), like the core of R₂⁺ | equal | parameters are held by the least tuple around them | `par_of_no_gap` [Lean] |
| L_λ, existential sentences, if the Σ₁ hull of ∅ is transitive (e.g. L_{ω₁}) | equal (the least stable ordinal) | every element of the hull has a definition | [memory] |
| Pure R₃: the core has gaps | equal | no relation crosses a hard wall, and walls are cofinal below S | the equality is in Lean (`core_isLeast_three`); that this is a case of `par_of_tail` is by reading |
| Well-orders with colours only; also with finitely many total monotone functions x ≤ f(x) | equal, gaps or not | the far region looks the same from every point | `par_of_threshold` [Lean] |
| Two copies of ω+1, with "x ≤ y" between them | **not equal**, though least copies exist and copies are closed under min and max | the gap point x_ω sees a height that no core point sees | `Ex.main`, k = 1 [Lean] |
| Ordinals with Ω and the graph of a weakly increasing collapsing function ψ | equal iff ψ is constant from some point below S on | otherwise the gap point ψ(S) shows the difference | `collapse` [Lean] |
| Linear orders with colours, at every quantifier rank | equal | the view is composed of finitely many kinds of pieces | `par_of_additive` [Lean], composition method [known] |
| ψ closed under x ↦ ε_x, language with + and ω^x only | **not equal** | the language does not reach the last growth of ψ | `NOTE-3.md`, 3 [hand] |
| Colours and total monotone functions x ≤ f(x), at every quantifier rank | equal | S is a clean cut | `par_of_cuts` [Lean], composition method [known], link [hand] |
| L_{ω₂} with ω₁ as a constant (V = L) | **not equal** | a countable ordinal in the gap codes the list of all demands | NOTE, 3 [hand] |

## Outposts

Source: (own) an idea of this round; (seed) from the order; (here) from older notes. "Row" is the nearest blocked row; the distance is large if nothing about E or I is touched.

| | Question | From | First test that can fail | Yes / no would mean | Effort | Row, distance |
|---|---|---|---|---|---|---|
| **1** | Is there one property that explains all known cases of equality, with gaps or without? | seed | find M with least copies and S < K | yes: a check list for any system. Least copies alone are not the reason | small. **Done** | 4, 5; large |
| **2** | How many parameters must one test? Is one enough? | own, from Baker–Pixley (near-unanimity functions in universal algebra and constraint satisfaction) | a system where all single points can be fixed, but not two | if copies are closed under medians, one is enough; otherwise no bound, even with least copies | small. **Done** | 4, 5; large |
| 3 | Can a gap point code the whole list of demands? | own, from fine structure | L_{ω₂} with constant ω₁ | yes there: a second typical way to S < K | small. **Done by hand** | 4, 5; large |
| **4** | Binary relations and least copies, copies closed under minimum: is one parameter enough? | own | two parameters with one common neighbour | no: one binary relation is enough for any number of parameters | small. **Done**: no | 4, 5; large |
| **5** | Collapsing functions given by their graph: when is S = K? | own | ψ weakly increasing and nothing else | exact answer: the last growth of ψ decides. Such ψ are neither total nor above the identity, which is what 1 needs | small. **Done** | 4, 5; large |
| **6** | The ladder: S₀ = S, S_{n+1} = stage for parameters below S_n; K = sup S_n. Which lengths occur? | own | a system with S₀ < S₁ < S₂ | with monotone thresholds at most one step for each function, and this is sharp; with one function without monotony no finite bound (`NOTE-2.md`, 2) | medium. **Done** | large |
| **7** | A weakly increasing ψ with + and ω^x beside it: does "ψ is constant from some point below S on" still decide? | own | a third reason for equality through addition | yes, it decides. Addition only moves S: past the last growth of ψ if the language has the functions of the closure (`NOTE-2.md`, 1) | medium. **Done**, half in Lean | large |
| 8 | How hard is it to decide S = K for computable relations on a fixed order such as (ω+1)·2? | own | build relations for a Π₂ or Σ₃ question into the toy example | complete at some level: no simple test can exist in general, a reason has to come from the system | medium | large |
| **9** | The same question with games of length n in place of one step (formulas of rank n) | here (the relations ≤ₙ) | does the proof of `par_of_tail` survive two moves? | not that proof; but for coloured linear orders S = K at every level, since the view is composed of finitely many kinds of pieces (`NOTE-3.md`, 2) | medium. **Done** for coloured orders; main step in Lean | large |
| **10** | Finitely many relations, copies closed under minimum: is the ladder finite? | the second climb | a system closed under minimum in which one function is used for two steps | **yes**, with a bound that depends only on the relations and arities (`NOTE-3.md`, 1) | medium. **Done** in Lean | 4, 5; large |
| **11** | Collapse with a closure richer than the language (x ↦ ε_x inside, only + and ω^x outside): S < K? | the second climb | substitution of a smaller critical value for ψ(S) | **yes**, S < K (`NOTE-3.md`, 3); the general rule "language against closure" is a conjecture | medium. **Done** by hand | large |
| **12** | Levels n ≥ 2 for colours with total monotone functions x ≤ f(x): Sₙ = Kₙ? | the third climb | does `par_of_additive` survive if E is additive only for points far apart? | **yes**, at every level: S is a clean cut (`par_of_cuts`, `NOTE-4.md`, 4) | medium. **Done**, main step in Lean | large |
| **13** | Are medians alone enough to bound the ladder? | the third climb | the tower, changed to be closed under medians | **yes** (`bound_median`, `NOTE-4.md`, 3) | medium. **Done** in Lean | 4, 5; large |
| 14 | Trees or partial orders in place of linear orders, with additive colourings of paths | the third climb | a definition of "stage" that makes sense | shows whether the linear order matters | large | large |
| 15 | Other closure properties (near-unanimity functions with m places): size of the test, length of the ladder, as functions of m | the fourth climb | m = 4: does the proof of `par_iff_small` still find two points around y? | a dictionary between closure properties and what must be tested | medium | 4, 5; large |
| 16 | Can Sₙ = Kₙ hold for one n and fail for a larger one, and conversely? | the fourth climb | a cut that is clean, but only visibly so at a higher level | shows whether equality at the first level says anything about the next | medium | large |
| **17** | Closed under minimum or medians: does a test on tuples of bounded size decide S = K? | coordinator | a structure in which all small tuples can be copied | medians: **yes**, 2r+1 points. Minimum: **no**, even in one fixed language; only the number of parameters is bounded (`NOTE-4.md`, 1 and 2) | medium. **Done** in Lean | 4, 5; large |

Ranking of the open ones: 16, 15, 8, 14.

## Killed

- *"With closure under minimum, small tuples decide."* False, `Blocks.main`.
- *"Monotony, not closure under minimum, bounds the ladder."* False, `bound`.
- *"Least copies are enough for S = K."* False, `Ex.main`.
- *"Closed under min and max is enough."* False: the example for k = 1. It only reduces the test to one parameter.
- *"One monotone function f, given by f(x) ≤ y, never separates the stages."* False if f is not total: x_i ↦ y_i on two copies of ω+1. Whether finitely many functions can be replaced by infinitely many is not known to me.
- *"It is the arity that makes many parameters necessary."* False: my first example had a relation with k+1 places, the final one has a binary relation.
