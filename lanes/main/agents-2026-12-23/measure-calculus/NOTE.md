# Stage 3: a finite calculus for the iterates of one measure, the simplest case

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-measure-calculus`. No existing module and not ROADMAP.md was changed.

**Status.** For the order structure on a regular uncountable θ (`order r h` of `../partial-measure/NOTE.md`) the points without parameters in every iterate have finite names, with a normal form and a primitive recursive comparison that is right in every iterate. For finite patterns of points alone the benchmark results hold. For patterns that also carry the moving maps two of them fail along ω: least copies, and agreement between index orders. The structure is poor, and most of the good results come from that.

Modules, prefix `RoadCrossRootMainMeasCalc`: `Iter`, `Name`, `Pat`, `Move`; namespace `LogicUnity.CrossRepo.MainMeasCalc`. Official build passed, 3667 jobs (`scratch/build-summary.log`). Audit `scratch/AxCalc.lean`: 161 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, weak or missing, first

- **Least copies fail with movers.** A pattern of seven seeds with two partial maps has copies along ω and no pointwise least one (`no_least_copy`).
- **Index orders do not agree with movers.** "Seed 0 goes to seed 1, seed 2 is fixed" occurs along ω^ω and not along ω (`not_along_nat`).
- **The case is easy because the structure is poor.** Its functions can only add a fixed ordinal below ω^ω to one argument, or return a constant. So every point depends on at most one seed. There is no addition of two points and no membership.
- **Recovery is nearly built in.** The pattern of a tuple contains, for each point, its whole distance to the seed below it. With the order, the seeds and the constants alone, the map is not recovered (`marks_do_not_recover`).
- **Agreement without movers is nearly built in too:** one comparison program, which does not mention θ, serves all iterates.
- **Constants from ω^ω to θ have no name here.** They are points of every iterate, but each needs itself as a parameter.
- **No strength, no use in a proof, nothing on Track A.** The iterates exist in ZFC for every regular uncountable θ, for example ℵ₁; no theorem here has a large cardinal hypothesis. The "measure" decides only the sets of the structure and is the club filter there.
- Movers are maps of one iterate into itself that come from increasing maps of the index order. Compositions of movers, and patterns that prescribe where a mover is not defined, are not treated.
- No claim of novelty; no literature was searched for this target.

## 2. The points [Lean, `Iter`]

`Pos θ I` is the ordinals below θ, followed by one copy of ω^ω for each index i in I. The pair (i, δ) stands for "seed i plus δ".

| Theorem | Statement |
|---|---|
| `iterIso` | for every linear order I, `Pos θ I` is order isomorphic to the iterate along I; ordinals are the constants, (i, 0) is seed i (`pt_seed`) |
| `ext_pt` | the map of an increasing σ : I → J sends (i, δ) to (σ i, δ) and fixes the constants |
| `free_iff` | the points with a name by a function without parameters other than 0 are the ordinals below ω^ω and all (i, δ) |

## 3. Names [Lean, `Name`]

A name is a seed or 0, and a finite list of numbers [k₁, …, kₘ]: the seed plus ω^k₁ + … + ω^kₘ. Every list is a name.

| Theorem | Statement |
|---|---|
| `named_iff_free` | the points with a name are exactly the points without parameters |
| `nf`, `nf_idem`, `nf_iff` | normal form: drop each exponent that a larger one follows; a name is normal iff its exponents do not increase |
| `pt_eq_iff` | two names have the same point iff their normal forms are equal |
| `nlt_iff` | the comparison `nlt` is right in the iterate along every linear order I, for every regular uncountable θ |
| `nf_primrec`, `nlt_primrec` | both are primitive recursive if the order of the indices is; for indices in ℕ: `nlt_computable`, `nf_computable` |
| `ext_ev` | maps of the indices act on names by renaming the seed |

Well-ordering of I is not needed for any of this.

## 4. Patterns of points [Lean, `Pat`]

A pattern is a tuple of points over a finite index order with m elements, all of them used. A copy along I is its image under an increasing map into I.

| Theorem | Statement |
|---|---|
| `exists_origin`, `origin_unique` | every finite tuple of points is a copy of exactly one pattern |
| `same_iff` | same pattern iff the same constants and distances, and the same order of seeds |
| `occurs_iff` | a pattern with m seeds occurs along I iff I has at least m elements |
| `least_copy`, `least_unique` | along a well-order, a pattern that occurs has exactly one pointwise least copy |
| `agree` | order and equality of two names are the same in all copies, for all index orders and for any θ, θ' |
| `recover`, `recover_iter` | a map between iterates that keeps the pattern of every pair is the map of an increasing map of the indices, and of only one |
| `marks_do_not_recover` | the map "seed i plus δ goes to seed i plus ω·δ" keeps the order, the seeds and the constants and does not come from the indices |

## 5. Patterns with movers [Lean, `Move`]

A pattern now also carries partial maps between its points. A copy must extend each of them to the map of an increasing σ : I → I.

| Theorem | Statement |
|---|---|
| `movers_need` | in a copy along any well-order each mover keeps constants, distances and the order of seeds, and moves no seed down |
| `movers_occur_iff` | these conditions suffice along the index order ω^ω, for any number of movers |
| `not_along_nat` | they do not suffice along ω |
| `no_least_copy` | along ω: seven seeds, one mover with 0 ↦ 3, 3 ↦ 5, a second with 4 ↦ 5, 5 ↦ 6. The indices 0,1,2,3,4,6,8 and 0,1,2,3,5,6,7 both give copies, and nothing below both does |
| `nat_iff`, `nat_decidable` | finitely many pairs of numbers belong to one increasing map of ℕ iff no pair goes down and no gap shrinks; this is primitive recursive |

These statements are about `Pos θ I`; `iterIso` and `ext_pt` carry them to the iterates. The reason for the failure: a mover asks that the distance of two seeds is at most the distance of their images, and a lower position of the first seed makes this harder. The proof of `no_least_copy` uses only finite indices and maps i ↦ c + i, so the same pattern has no least copy along any infinite limit ordinal [hand].

Not settled: whether a pattern with one mover always has a least copy, and which patterns occur along other well-orders. Along ω `nat_decidable` tests a given copy; a test whether some copy exists along ω was not proved.

## 6. The completion test of ROADMAP against this case

| Part of the test | This case | With addition of ordinals or membership |
|---|---|---|
| Recursive finite calculus | Yes: names, normal form, comparison, action of the maps (`nf_primrec`, `nlt_primrec`, `ext_ev`) | Addition: a point can use several seeds, so names become sums of seeds; a normal form is plausible [conj]. Membership: names are as rich as the functions of the model, and a recursive calculus needs a chosen fragment |
| The four results | Without movers: all four. With movers: which patterns occur is known along ω^ω; least copies and agreement of index orders fail along ω; the comparison of names is not affected | The two failures concern the index order only and use seeds alone. They stay for every measure whose maps between iterates come from increasing maps of the indices and move the seeds in the same way [hand] |
| What the patterns recover | Yes: exactly the maps that come from the indices (`recover_iter`), if distances belong to the pattern | Not built in any more: a map could respect sums and not come from the indices |
| Comparison under iteration | Names compare alike in all iterates (`agree`). For the measures at two cardinals θ, θ' the earlier `order_compare` | `Measured.compare` is general; each new structure must be shown to satisfy its hypotheses |
| Strength from both sides | Nothing | Not treated |
| Use in an actual proof | None | None |
| Track A: one construction for the four families | Nothing | Nothing |

So this case does not finish stage 3. It gives the first two parts for a structure that needs no large cardinal, and it shows what to expect of the second part: least copies of patterns with several movers cannot be asked for in the form "pointwise least along ω".

## 7. For the roadmap

- Row "One measure", Has: "for the order structure on θ: finite names for all points without parameters in every iterate, primitive recursive normal form and comparison (`RoadCrossRootMainMeasCalc*`: `named_iff_free`, `nlt_iff`, `nlt_primrec`); for patterns of points the four benchmark results and recovery of the maps (`occurs_iff`, `least_copy`, `agree`, `recover_iter`) [Lean]".
- Lacks: "the same for a structure with addition or membership; patterns with movers have no least copies along ω (`no_least_copy`) and do not agree between ω and ω^ω (`not_along_nat`) [Lean]".
  **Remark (audit 21):** too general. `no_least_copy` is about one pattern; two seeds with the first moved to the second have a least copy along ω [Lean, `../audit-21/scratch/MoverLeast.lean`]. Write "some patterns with movers have no least copy along ω", and "which patterns occur differs between ω and ω^ω".
- In the completion test, say whether "unique pointwise-least copies" is meant for patterns of points or for patterns with several movers. The second fails already here.

## 8. Next

The same calculus with addition: relations of the ordinals below θ with order and sum that the club filter decides. First question: does the club filter decide them, and is every parameter-free point a sum of seeds and an ordinal with a finite name? If yes, sections 3 and 4 can be repeated with real content in the recovery theorem.
