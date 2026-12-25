# walls3-additive (lane B, 25 December 2026)

Order 3 with addition, R₃⁺: the relations ≤₁, ≤₂, ≤₃ over (0, +, ≤), + as graph on the segment (`presents (· ≤ 3) true R`).

1. Is a pointwise minimal covering of a finite set closed under summands exact? **Yes** [Lean, no hypotheses].
2. Are the hard walls below the supremum of the core exactly the values? **Exactly if the core has no gap** [Lean]. Whether the core of R₃⁺ has a gap is open here; Carlson expects gaps in general.

All modules: `lean/LogicUnity/CrossRepo/RoadWallsAdd{Def,Hat,Two,Three,Core}.lean`, axioms propext, Classical.choice, Quot.sound.

## 1. Minimal coverings

A *covering* of U (finite, each decomposable member is a sum of two smaller members) keeps the order, zero, sums, indecomposable points and the rows (`ACov`). It is *minimal* if no covering lies pointwise below it (`AMin`); below every covering there is a minimal one (`exists_min_below`).

- `minimal_exact_add`: in R₃⁺ a minimal covering adds no relation of the rows one to three. `minimal_exact_add_two`: the same in R₂⁺ (there known, Carlson 2009; done first, as the test).
- `exists_copy`: below every covering in R₃⁺ there is an isomorphic copy (rows and sums), and all its points lie in `sourceCore 3 true R`.
- `row_one`, `row_two` (`RoadWallsAddTwo.Cx`) hold for any number n ≥ 2 of rows.

**Which steps of the pure proof used that there are no sums, and what replaces them.**

| Pure proof | With addition |
|---|---|
| new places can be chosen point by point | only for the indecomposable points. A covering is the extension by sums of its values there (`Frame.cov_eq`), and an increasing map of the indecomposable points into such points extends to a covering of order and sums (`Frame.glue`) |
| points that do not take part stay | a later sum with a moved term moves too, but only down. All sources of relations, and all targets in the rows 2 and 3, are indecomposable; so only a ≤₁ x with x a sum has to be looked at. If a has not moved, it is kept by betweenness, since a < new x ≤ old x |
| moving the points from b on below f(b): the points of [a, b) are not mentioned, since they are not below f(a) | they occur as terms of the moved points. So the statement reflected at f(a) speaks of all places u of [a, b) (`Slide`); it holds since every u < f(a) lies below the old places |
| `Phi`, clause on a bound point y: the block {j : y ≤₁ j} has copies above any q | the points of the block have terms in [b, y), which move as well. The clause speaks of all places u of [b, y) (`PhiB`). It is used once, with the old places of [b, y): these are the highest, so the relations hold for the final lower places |
| reflected points may be any ordinals | the statement only asks that later places absorb earlier ones, x + y = y (no quantifier). At the end each place is replaced by the first term of its normal form (as in N:additive-rows, (R1)) |

A relation between a sum and its terms goes into a statement by naming the partial sums (`Sg.sum`), which costs no further block. The rest, the choice between moving [a, b) and moving the points from b on, is as in N:walls3-cover-row, section 2. No configuration was found where addition does harm.

## 2. Hard walls and values

A *least set* is a finite closed set with no covering below it other than itself. The *core* consists of the points of least sets, a *value* is the largest point of one. For orders 2 and 3 this core is `sourceCore`, the core by isomorphic copies (`core_eq_two`, `core_eq`, from section 1).

For every number of rows n ≥ 1, with addition:

- `value_iff`: the values are the hard walls that lie in the core.
- `add_wall`: if κ is a hard wall, κ + x is one for every x < κ. (Reason: a source u with κ < u is indecomposable, so κ + x < u.) In pure Rₙ there is no such law.
- `core_add`, `core_rest`: the core is closed under sums, and with κ + x (κ indecomposable, x < κ) it contains x.
- `gap_wall`: **the failure in concrete form.** Let x be a gap: x not in the core, but below some point of it. Take an indecomposable value κ > x (`exists_ind_value`). Then κ + x is a hard wall below a point of the core and is no value.
- `walls_are_values_iff`: so the hard walls below the supremum of the core are the values if and only if the core has no gap.

So exactness alone gives the pure theorem but not the one with addition. The difference is the walls κ + x: they do not need to be values, and they are none as soon as x is a gap.

**Is there a gap?**
- Orders 1 and 2: the core is an initial segment [source: Carlson 2009, Theorem 14.14, for his variant of the relations; our elementary version not compared], so there the answer to question 2 is yes under that reading.
- Order 3: open here. Carlson 2009, section 16, says that with the elementary definition "the core will not generally be an initial segment of the ordinals"; no example or proof is given there [reading of others, N:novelty]. If he is right for order 3, the answer to question 2 is no.
- I did not go on with this. An argument on the first gap leads to limits of points with a common ≤₃-successor, that is, to the neighbourhood of row 35 of `BLOCKED-OPUS56.md`; and lane F has the question for pure R₃.

## 3. Open

- Whether the core of R₃⁺ has a gap (question 2).
- Uniqueness of the minimal copy in R₃⁺. For pure R₃ it is proved (`RoadWalls3Unique`, lane F); the places of sums would have to be treated as in section 1.

Rows 33, 35, 36, 37 were not touched; no safeguard stop.
Page texts: `texts.py` (not applied). Checks: `scratch/chk.sh`, `scratch/flt.sh`.
