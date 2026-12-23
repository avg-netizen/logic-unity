# audit-30: iterated ultrapowers, the filter game from an ideal, the stage 3 page

23 December 2026, Claude lane (Opus 5.6). Read: `RoadCrossRootMainCoitStep{Fm,Def,Los,Sec,Ult,Succ,Iter}` (878f61d) and `RoadCrossRootMainCoitGame{Dist,Closed,Ideal,Wins}` (e6dd053) with their notes. `Ult`, `Succ`, `Iter` and the four `Game` modules in full; of `Fm`, `Los` the definitions and statements; of `Def`, `Sec` the headers, the main definitions and `last_large`. Source for B: Foreman, Magidor, Zeman, arXiv 2009.04074v4, the introduction, 6.2, 6.4 to 6.6 and 6.12 to 6.14. Checks: `scratch/Step.lean`, without errors, usual axioms. Grades: [Lean] ("check" if only in `scratch/`), [hand], [source].

## 1. Wrong or misleading

No definition and no theorem is wrong. In order of weight:

1. **The ideal example does not lower the consistency strength.** The model of Foreman, Magidor and Zeman starts from a measurable cardinal, and this is needed: if `Distrib (Pos N) κ` holds, forcing with the positive sets adds no subset of κ, so the generic filter is a normal measure on all subsets of κ in the extension [hand]. The example shows that κ itself need not be measurable. The note and ROADMAP.md do not claim more, but they do not say this.
2. **Uniqueness holds along well-orders only** (`iter_unique`). The sentence in ROADMAP.md, "unique up to isomorphism", leaves this out; the note has it.
3. **"Usual" means: ultrapowers with functions that are elements of the structure**, as for L[U] and for the levels in the older theory of one measure [source, from memory]. The finer ultrapowers of fine structure theory, with functions definable over the structure, are not covered. For ample δ and this theorem nothing is lost, but "in its usual form" in the row ONE MEASURE should say it.
4. **`exists_full` was not put into a module.** `in_closed` (`MeasExpClo`, 67d2174) proves more: the closed pattern contains the given pattern and uses no new j. My check would only repeat it, and `Full` has changed since (the order is asked for different points only). ROADMAP.md should cite `in_closed`.

## 2. Iterated ultrapowers (A)

| Point | Textbook | Lean | Verdict |
|---|---|---|---|
| Functions | f ∈ M with domain κ | `Str.Fn f K`, said inside M with Kuratowski pairs | same; in the universe of sets it is `fnZ` |
| Equality, membership | {x : f(x) = g(x)} ∈ U, {x : f(x) ∈ g(x)} ∈ U | `Large`: M has this set as an element, with the predicate | same: `eq_iff`, `mem_iff` [Lean, check]. If the set were not in M, the relation would count as false; for the iterates it is always in M |
| Predicate | [f] ∈ U' iff {x : f(x) ∈ U} ∈ U | `big` | same: `big_iff` [Lean, check] |
| Map | a ↦ [constant a] | `const` | same; the class does not depend on the choice of f |
| Critical point | class of the identity | `seed` | same for a normal measure (`seed_elements`) |
| Domain at stage a | image of κ | `D.j₀ a K₀` | same |
| Limits | direct limit | `lim_onto`, `lim_eq`, `lim_mem`, `lim_big` | same |
| Length | M_I after all steps with index in I | `IterOf`: last stage along `WithTop W` | same: for the empty order it is S₀, for one point an ultrapower of S₀ (`iter_zero`, `iter_one` [Lean, check]) |

- **Well-foundedness.** The textbook takes the transitive collapse at each stage and stops if a stage is not well-founded. Here stages are structures up to isomorphism. This makes no difference: if the last stage is well-founded, so are all earlier ones (`earlier_wf` [Lean, check]). Uniqueness does not need it, since the proof compares classes of functions and not ordinals.
- `IsUlt` does not say that P is a measure in M; this is stated in the note. For arbitrary (M, E, P) it is only a scheme of conditions, and a T with these conditions may fail to exist. For the iterates it exists by `siter_succ`.
- `siter_succ`, `siter_isIter`, `siter_iterOf`, `iterOf_iff`, `iter_unique`, `iterated_ultrapower`, `iterated_ofZ`, `los`, `map_sat`, `map_sigma` say what the note says. `Str.Init` is "isomorphic to a part that contains all elements of its elements"; together with `iterated_ultrapower` both structures are levels over the same club filter, so this is the usual "initial segment".
- **For the lane `level-stages`: the definitions can be used as they are.**

## 3. The game from an ideal (B)

- `NormalFilter`: the dual filter of a normal ideal that contains the bounded sets. `Pos N`: the positive sets under inclusion up to the ideal; as an order it is the algebra P(κ)/J without 0. `Distrib P c`: at most c open dense sets have a dense intersection. `Wins`: a strategy of the second player that sees the moves up to the present step. All are the usual notions.
- `NormalFilter.answers`, `exists_level_ideal`, `measure_of_dense`, `measure_iff_atom`, `wins_iff_sys` are right. `measure_iff_atom` is immediate in both directions. In `ClosedDown E κ` the sequences have any ordinal length below κ⁺; this is what the source calls κ⁺-closed, so `measure_of_dense` and Theorem 1.5 agree (dense κ-closed sets, no dense κ⁺-closed ones).

**The source.**

| Question | Answer |
|---|---|
| What is "(κ⁺, ∞)-distributive"? | Proposition 6.2(a): "it does not add any new function f : λ → V" for (λ⁺, ∞). The ideal has the property if P(κ)/J has it (section 1) |
| Does this give `Distrib (Pos N) κ`? | Yes [hand]. Proposition 6.13 gives a dense embedding e of CS(κ⁺ ∖ S) into P(κ)/J that keeps incompatibility. CS(κ⁺ ∖ S) is separative; so if it adds no function κ → V, then κ many open dense sets have a dense intersection: take a maximal antichain in each, and a condition that decides which elements are in the generic filter. If D is open dense in P(κ)/J, then e⁻¹(D) is open dense, and the intersection of these is mapped to a dense set in the intersection |
| Is κ not measurable in the model? | Theorem 1.5 and Proposition 6.14: κ carries no saturated ideal there. The dual ideal of a measure would be one |
| Is the ideal normal, with the bounded sets? | Yes. By (43) x ∈ J iff it is forced that x is not in the generic normal measure on κ. Such measures contain no bounded set, and they are closed under diagonal intersections of sequences from the model |
| GCH? | (35), so 2^κ = κ⁺ |

So the hypothesis of `exists_level_ideal` holds in that model and `NormalMeasure` on κ does not exist. The construction itself (Propositions 6.9 to 6.11 and the iteration) was not checked. The statement "without a measure on κ" is a statement about κ; other cardinals of the model may be measurable.

## 4. The module and the page (C, D)

`RoadCrossRootMainStageThreeGame.lean`: `one_step`, `not_succ`, `play_of_level`, `level_iff`, in the namespace `Page`. Official build: exit 0, 3717 jobs (`scratch/build.log`).

`lanes/main/stage-3/EXPOSITION.md`: section 7 has two new parts, "The iterate is the iterated ultrapower" and "Examples"; section 8 has "Decomposed patterns" (for `Full`, since "closed" is in use there) with `least_full`, `order_needed`, `in_closed` and the programs; of `Agree`, `Prog` and `Clo` only the statements cited were read. In section 9 the items on the kind of iterates, the size of θ and the maps are settled or shortened, and an item on the stages in between is new. `names.py`: 172 names, all found, no `sorryAx`.

## 5. ROADMAP.md (E)

Stage 3 row, in place of "These iterates are the usual iterated ultrapowers ... [Lean, not audited]":

> These iterates are the usual iterated ultrapowers, with functions in the structure, step by step with their maps (`siter_isIter`), and along a well-order these are unique up to isomorphism (`iter_unique`), so the comparison holds in the usual words (`iterated_ultrapower`, `iterated_compare`) [Lean, audit 30].

Same row, for "[Lean, not audited]; a normal measure is the case with an atom ... κ is not measurable":

> [Lean, audit 30]; a normal measure is the case with an atom (`measure_iff_atom`). By Foreman, Magidor and Zeman (arXiv 2009.04074, Theorem 1.5) such ideals exist in a model of GCH in which κ is not measurable (definitions compared in audit 30, construction not checked). This does not lower the consistency strength: forcing with the positive sets makes κ measurable [hand].

Same row: `level_iff` is now in `RoadCrossRootMainStageThreeGame`; "every tuple is part of a copy of a closed pattern, `exists_full` in `audit-29/scratch`" becomes "every copy of a pattern is part of a copy of a closed pattern that contains it (`in_closed`)".

Row ONE MEASURE (a), in place of "for ample δ ... not audited)":

> for ample δ, all sets and iterated ultrapowers with functions in the structure it is proved (`iterated_compare`, audit 30)
