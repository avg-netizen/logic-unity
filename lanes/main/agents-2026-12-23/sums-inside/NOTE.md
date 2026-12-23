# sums-inside: addition inside the iterates of one measure, together with the points

Structures: the iterates M_I = `SIter hE H I` of (L_δ[V], ∈, V) along a linear order I, points κ_i. Hypotheses everywhere: `Ample δ`,
`NormalAt V κ δ`. The world of I is `KI hE H I`, the elements of the image of κ in M_I. All ordinals below κ are in it as constants.
Facts: x < y, x + y = z, x is indecomposable, x is a point; each with its negation. Patterns `SPat`: decomposed (`Full`: every variable is built from
indecomposable ones by sums, and these are compared with each other), and "is a point" is decided for each indecomposable variable and asked of
no other.

## Weak points first

1. **Without the points the calculus does not see the iteration** (`sum_low`). If a pattern that occurs does not say of any variable that it is a point,
   its least copy consists of constants below ω^ω, the same for every linear order I, the empty one and the bad ones included. They lie
   below all points. The least copy never uses the maps. Only the fact "x is a point" makes the calculus speak about M_I.
2. **Recovery (part 5) fails whenever it says something, also with sums** (`sum_recover`): `Recover I J` holds iff there is no increasing map I → J. Addition
   does not replace the facts that were missing in `coloured-points`. The wrong map is x ↦ ω·x: it keeps order, sums, indecomposable elements and points,
   in both directions, and fixes each κ_i; it moves 1 to ω.
3. **The weaker part 5, at the named elements only, is empty too** (`named_recover`): it also holds iff there is no increasing map I → J, because 1 is named
   along every I (`named_one`).
4. Parts 2, 3, 4 hold only for the good I (finite, or beginning with a copy of ω), as in `coloured-points`.
5. **The programs are not new.** That for occurrence and that for comparison are the programs of `plus` (`...MeasExp*`), after a translation of the
   patterns. The names have the same order (`sum_plus`), and only their values differ by one step (below).
6. In the part on sets from L_δ[V] the patterns are given in normal form (a word and lists of places), not by facts. For one colouring each
   pattern with facts has this form (`deco_main`); for two colourings this is [hand], with the same proof.
7. `sums_rule` is as near to a reformulation as `compare_iff_rule`: it moves the question from sums to words. The sets X that fit all give the same names in
   the same order, so this calculus does not distinguish them.

## 1. Which part holds for which I

| Part | Holds for | Name |
|---|---|---|
| 1 occurrence | all linear orders I: there is m with "D occurs along I iff I has m elements"; one program with input (D, number of elements of I or "infinite") | `sum_occ`, `sum_occ_prog` |
| 2 least copies | exactly the good I; for patterns without points every I | `sum_least`, `sum_low` |
| 3 comparison | exactly the good I, one program for all of them | `sum_compare`, `sum_tests` |
| 4 agreement | all pairs of good I, J; for I with itself exactly the good I | `sum_agree`, `sum_agree_self` |
| 5 recovery | exactly the pairs without an increasing map I → J | `sum_recover` |

**Is the least copy the one in `plus`, or does it lie lower?** It lies lower by one step, and only in the part without points. A least copy is a list of names for each
variable, not depending on I (`sum_value`); the value of the variable is the sum. Values:

* (0, a+1) is the constant ω^a (`el_pow`). In `plus` it is ω^(a+1): there 1 is excluded by a fact, since 1 has the extra predicate `one`.
* (j+1, 0) is the j-th point κ_j, counted from 0 (`el_point`), and (j+1, a) is the a-th indecomposable element after it (`el_next`), that is κ_j·ω^a.

A constant never replaces a point, because "is a point" and its negation are facts; an indecomposable variable that is not said to be a point is replaced by
a constant only if it has to lie above no point.

## 2. Recovery

* Maps from the index orders carry copies (`sum_emb`). A map that carries copies gives an increasing map σ of the index orders by its values at the points
  (`sum_index`), and it keeps order and sums on finite sums of indecomposable elements (`carries_sum`).
* b ↦ ω·b on κ is a set of L_δ[V] (`om_lev`); so x ↦ ω·x exists in every M_I (`kom`), with ω·(x+y) = ω·x + ω·y, ω·κ_i = κ_i, and x indecomposable iff ω·x is
  (`kom_add`, `kom_pt`, `kom_ind`, `kom_point`).
* **"Named"** means: x is a value of the least copy of some pattern along I (`Named`). For good I these are exactly the finite sums of the ω^a and the κ_j·ω^a, a < ω,
  κ_j one of the first ω points (`named_iff`).
* **Two facts repair the weaker part 5** (`sum_named_agree`): if g carries copies, g(1) = 1 and g(x·ω) = g(x)·ω for indecomposable x (`Keeps`; x·ω is the next indecomposable
  element), then g agrees with the map of σ at all named elements, for good I. The maps from the index orders keep both facts (`kmap_keeps`).
* [hand] Both facts are needed. Without the first: x ↦ ω·x. Without the second, for well-founded M_I: write x in Cantor normal form and replace the exponents κ_i + n, 1 ≤ n < ω, by
  κ_i + n + 1; this keeps 1 and moves the named element κ_i·ω.
* [hand] With both facts full recovery still fails: Ω·q + r ↦ Ω·Ω·q + r with Ω = ω^ω, r < Ω, keeps everything so far and moves Ω, which is not named.

## 3. One set from L_δ[V] together with addition

`sums C`: patterns with sums over indecomposable elements that are coloured by C.

* `sums_rule`: **names of sums can be compared by a program iff the coloured order of the indecomposable elements has a computable rule for names.** So addition neither helps
  nor harms; `tS t` is the program for sums from a program t for words. Occurrence and least copies are those of the words (`sums_occ`, `sums_least`).
* `Fit X`: X ∈ L_δ[V] consists of indecomposable ordinals below κ, each a limit of indecomposable ordinals, and the point of M_1 is in the image of X.
  With the colours "in the image of X" and "is a point": occurrence for every I by one program (`x_occ`, `x_occ_prog`), least copies and comparison exactly for good I
  (`x_least`, `x_compare`), agreement between any two fitting sets (`x_agree`). The program `tS limT` is the same for all fitting X. Names (j, a, b): the j-th point, then a times the
  next element of X, then b times the next indecomposable element.
* Examples in Lean: X_k = {ω^α < κ : α a nonzero multiple of ω^k} for every k ≥ 1 (`pw_fit`, `mem_pwS`). In general the limits of X in X fit as soon as κ is in the image of X
  (`der_fit`).
* [hand] {ω^(ω^β) < κ : β ≥ 1} fits too; ω itself has to be left out, since it is the next indecomposable element after 1. The multiples of ω^k among
  all elements need no set: x > 0 is one iff its last summand is ≥ ω^k.
* [hand] Not every set works: for K r.e. and not computable, the indecomposable ω^(λ+n), λ a limit, n ∈ K, allow no program along nonempty I, by `sums_compare` and `above_compare`.

Not covered: a point outside the image of X; more than one set; recovery with X; X with elements that are not indecomposable.

## Theorems (all [Lean]; at most propext, Classical.choice, Quot.sound)

| Name | Module `…MeasIn*` | Statement |
|---|---|---|
| `isum_lt_iff` | Sum | The order of two finite sums of indecomposable elements depends only on the order of the summands, also between two structures. |
| `deco_main` | Sum | A decomposed pattern is a word with lists of places, the same in all structures. |
| `add_lev` | Set | The graph of addition below κ is in L_δ[V]. |
| `law`, `pt_two`, `kiS` | Iter | Laws for all tuples below κ hold in M_I; what has a solution below κ has one below each point; addition in M_I. |
| `sys_least`, `sys_agree` | Grid | Least copies and agreement for ordered sums with points and next indecomposable elements. |
| `ki_sys`, `plus_sys` | Sys | M_I and `plus` are such structures. |
| `deco_iff`, `typ_cop` | Pat | Decidable form of the patterns; the pattern of k indecomposable elements and the sums of their beginnings. |
| `sum_occ` … `sum_agree_self` | Lev | The table above. |
| `sum_low`, `sum_plus`, `el_pow` | Low | Weak points 1 and 5; values of names. |
| `fun_set`, `om_lev` | Mul | A criterion for functions on κ to be in L_δ[V]; b ↦ ω·b. |
| `kom_*`, `kmap_kom` | Om | x ↦ ω·x in M_I. |
| `sum_recover`, `named_recover`, `named_iff`, `sum_named_agree` | Rec | Section 2. |
| `sums_rule`, `sums_tests`, `isum_lx` | Col | Sums over coloured indecomposable elements. |
| `x_occ`, `x_least`, `x_compare`, `x_tests`, `x_agree`, `pw_fit`, `mem_pwS` | X | Section 3. |

Files: `lean/LogicUnity/CrossRepo/RoadCrossRootMainMeasIn{Sum,Set,Iter,Grid,Sys,Pat,Lev,Low,Mul,Om,Rec,Col,X}.lean`; axioms: `scratch/Ax.lean`.

## Proposed text for ROADMAP.md, ONE MEASURE (b)

> Addition inside the iterates (`sums-inside`, [Lean, not audited]): order, sums, indecomposable elements and points on the image of κ in M_I. Without the points the
> least copies are constants below ω^ω, the same for all I, so this calculus does not see the iteration (`sum_low`). With them: occurrence by one program for all I, least copies,
> comparison and agreement exactly for the good I, with the programs of `plus`; names are finite sums of ω^a and κ_j·ω^a. Recovery fails whenever there is an increasing map
> (`sum_recover`), also at the named elements only (`named_recover`), because x ↦ ω·x carries copies; with the facts "x = 1" and "y = x·ω" it holds at the named elements
> (`sum_named_agree`). With a set X from L_δ[V] sums can be compared iff words over the indecomposable elements can (`sums_rule`); one program serves all sets of limits that contain κ
> in their image, for example {ω^α : α a nonzero multiple of ω^k} (`x_compare`, `pw_fit`).
