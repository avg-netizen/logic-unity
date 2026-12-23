# plain-measure: the main theorems on one measure in one file

`RoadCrossRootMainPlainMeas.lean` imports only mathlib and contains 24 definitions and 9 statements, no proofs. `...PlainMeasBase.lean` compares the definitions
with those of the library, `...PlainMeasProof.lean` proves the 9 statements from the library.

## Differences and limits, first

* **No difference in content was found between the plain definitions and those of the library.** L_α[V], "normal for a level" and "same" are equivalent for all V, κ, δ
  (`L_eq`, `normal_iff`, `same_iff`). Differences in form: formulas are an own inductive type; pairs and functions inside a structure are written without bounded
  formulas; the class ev(f) is a function on all elements of S and only its values at functions count; the image of κ at each step is not part of the system, its
  existence is.
* **Weaker than the library**: in the statements on iterations δ is an uncountable cardinal. The library has them for each "ample" δ, a notion with several
  auxiliary definitions, which was left out. In `TwoOrdinals` the level is that of the regular cardinal μ itself; the library also allows smaller δ.
* For δ ≤ κ the condition `NormalFor V κ δ` says little. `OneMeasure` assumes it for all δ, `OneMeasureLevel` for one large regular cardinal.
* No normal measure is constructed. `AllLevels`: a normal measure on κ for all sets and functions is one for every level. The conditions of `NormalAll` were not
  compared with another definition of a normal measure.
* `Comparison` assumes that the two iterates are well-founded. `IteratesWellFounded` gives this if the measure is normal for a regular level at or above ν.
* Left out: the last structure of an iteration of length θ as a level over the club filter (`iterated_ultrapower`); Łoś's theorem (`regular_los`), because it needs the
  functions with finite support and the product measure. The elementary maps follow from it and are stated for every iteration along a well-order.

## The definitions in words

| Words | Lean |
|---|---|
| A structure: a set, a relation read as ∈, a predicate | `Str` (M, E, P) |
| Formulas with ∈, = and the predicate; truth in a structure | `Fml n`; `Sat S φ x` |
| (X, ∈, V); the subsets of X definable over it with parameters | `on X V`; `Def V X` |
| L_α[V] = union of Def(L_β[V]), β < α; the structure (L_δ[V], ∈, V) | `L V α`; `lev V δ` |
| {ξ < κ : R(ξ)}; F is the graph of f on κ | `cut κ R`; `IsGraph κ f F` |
| V is a normal measure on κ for the sets and functions in L_δ[V]: subsets of κ, not ∅, closed under ∩, decides each set, contains the final segments, regressive functions are constant on a set of V | `NormalFor V κ δ` |
| The same for all sets and functions | `NormalAll V κ` |
| The same subsets of κ in both levels, the same large sets, the same levels up to the smaller length | `Same κ V V' δ δ'` |
| Inside S: p = (x, y); f(x) = y; f is a function on K; {x ∈ K : R(x)} is an element of S with P | `S.Pair p x y`; `S.Val f x y`; `S.Fun f K`; `S.Large K R` |
| T is the ultrapower of S by P: classes ev(f) of the functions f on K in S; =, ∈ and P hold for classes iff they hold for almost all x; j(a) is the class of the constant a | `IsUltrapower S K T j ev k` |
| Structures S_a, maps S_a → S_b, maps S₀ → S_a | `System S₀ W` |
| Iteration along W: S₀ at the start, the ultrapower at a next element, the direct limit at a limit | `IsIteration K₀ D`; `IsLim b` |
| N is the iterate of S₀ of length W, with the map j | `IsIterate K₀ W N j` |
| j keeps the truth of all formulas; j is an isomorphism; j is one onto a part closed under elements | `Elementary j`; `IsIso j`; `Initial j` |

## The statements [Lean]

| Statement | Theorem | From the library |
|---|---|---|
| `AllLevels` | `all_levels` | direct |
| `OneMeasure`: V, V' normal on κ for all levels have the same levels and the same elements in them | `one_measure` | `inner_one_measure` |
| `OneMeasureLevel`: the same for one level at a regular cardinal above 2^((2^κ)⁺) each | `one_measure_level` | `inner_unique` |
| `IteratesExist`, along each linear order | `iterates_exist` | `siter_isIter` |
| `IteratesUnique`, along well-orders, for every structure, with the maps | `iterates_unique` | `iter_unique` |
| `IteratesWellFounded` | `iterates_wf` | `wf_level` |
| `MapsElementary`, for a regular level | `maps_elementary` | `regular_map`, `iter_unique` |
| `Comparison` of iterates of length θ | `comparison` | `iterated_compare` |
| `TwoOrdinals`, κ ≤ κ' | `two_ordinals` | `level_two_kappas`, `norI` |

Number of the 24 notions that a statement uses, directly or not (`scratch/Deps.lean`, over the environment): `OneMeasure` 9, `AllLevels` and `OneMeasureLevel` 10,
`IteratesUnique` 11, `IteratesExist`, `IteratesWellFounded` and `MapsElementary` 20, `Comparison` and `TwoOrdinals` 21.

Also in the proof file: `L_zero`, `L_succ`, `L_limit` (the usual recursion), `kap_mem` (κ ∈ L_δ[V] iff κ < δ), `kap_inf` (κ is infinite). Axioms: `scratch/Ax.lean`.

## Proposed text for ROADMAP.md

> The main theorems on one measure can be read in one file that imports only mathlib, `RoadCrossRootMainPlainMeas.lean` (24 definitions, 9 statements): uniqueness for one κ,
> two ordinals κ ≤ κ', existence, uniqueness, well-foundedness and comparison of iterates, elementary maps. All 9 are proved in `...PlainMeasProof.lean`. For the
> iterations δ is an uncountable cardinal there; the library has the same for ample δ.
