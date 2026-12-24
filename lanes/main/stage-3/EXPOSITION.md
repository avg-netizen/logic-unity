# One normal measure: what a finite calculus can and cannot say about its iterates

For a mathematician who knows ordinals and has heard of measurable cardinals. State of 24 December 2026, morning.

A name in brackets is a theorem in Lean, in a module of `lean/LogicUnity/CrossRepo/`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem. A dagger † marks a theorem whose statement has had no second reader. The files `Names.lean` and `Names2.lean` in `lanes/main/agents-2026-12-23/stage-3-final/scratch/` print the statement and the axioms of every name on this page. Where two modules use a name, section 1 means the one in `PlainMeas`. The definitions and statements behind section 1 can be read alone: the files `RoadCrossRootMainPlain{Meas,More,Ale,Lal,Cla}.lean` import only mathlib and each other. More names, with hypotheses, are in `STATE.md`.

## 0. The question and the answer in short

**Asked.** Carlson's *patterns of resemblance* describe ordinals by finite diagrams: which diagrams occur is decidable, each has a least copy, and the points of least copies are names that a program compares *(source)*. Is there such a calculus for a measurable cardinal, whose diagrams speak about the maps between the iterated ultrapowers of one normal measure? It should say something about the measure, and it should be of use in a proof.

**Proved.** Two levels L_δ[V], L_δ′[V′] can be compared for all limit lengths, if their long iterates are well-founded (section 1). For the points of an iterate with order and sums there is a calculus of finite closed sets with a representation theorem, least copies and a comparison of names (section 2). For order and moving maps there are several (section 3).

**Failed.** None of these calculi says anything about the measure, and as long as they speak about the points alone there is a reason (section 4). Taking all finite diagrams fails, for sums and for moving maps. No proof outside the subject has been found that needs one of the calculi (section 5).

**Left.** A calculus that also speaks about elements of the iterates that are not such points; work on it was stopped, nothing is refuted.

## 1. One measure

**Definitions.** Let V be a family of subsets of an ordinal κ. The levels L_α[V] are built like Gödel's constructible hierarchy, but the defining formulas may also ask whether a set is in V. We call V **normal at δ** if V is a normal measure on κ as far as L_δ[V] can see:

- V contains every final segment of κ and not the empty set;
- for subsets of κ in L_δ[V], V is closed under intersections of two sets and contains each set or its complement;
- if f : κ → κ is in L_δ[V] and f(ξ) < ξ for all ξ in a set of V, then f is constant on a set of V.

Think of δ > κ. A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]; κ has one if and only if κ is a measurable cardinal [`measurable_iff`]. Nothing here proves that such measures exist. Let κ⁺ be the next cardinal, and κ⁺ of L[V] the least ordinal above κ onto which no function in L[V] maps κ.

**From κ⁺ on, κ determines everything.** If V and V′ are normal on κ at κ⁺, then L_d[V] = L_d[V′] for every d, and V and V′ contain the same elements of this level [`one_measure_plus`]. This is the classical uniqueness theorem (Jech, *Set Theory*, 19.14(ii)), with the hypothesis at κ⁺ only.

**Condensation.** Let δ > κ be a limit, V normal at δ, X ⊆ L_δ[V]. Suppose that every true statement "there is y with φ(x, y)", x from X, φ with bounded quantifiers only, has a witness in X. Then (X, ∈, V) is isomorphic to a level L_d[V′], V′ normal at d on some κ′ ≤ κ [`limit_condensation_normal`]. V′ is V there if κ ⊆ X, and not if κ′ < κ.

**Iterates.** The ultrapower of L_δ[V] by V consists of the functions on κ in L_δ[V], modulo "equal on a set of V". The step can be repeated along a well-order; at limits one takes direct limits. Let δ > κ be any limit, for example κ + ω, and V normal at δ.

- An iterate of each length exists and is unique [`limit_iterates_exist`, `iterates_unique`]. It may be ill-founded. All are well-founded if V is a normal measure on all subsets of κ [`limit_iterates_wf`], or if δ ≥ κ⁺ of L[V] [`wf_long`†].
- **A well-founded iterate is again a level** L_δ′[V′] with δ′ ≥ δ, V′ normal at δ′ on the image of κ [`limit_ultrapower_level`].
- **A long iterate forgets where it came from.** Let θ > δ be regular and uncountable. If the iterate of length θ is well-founded, it is L_δ′[C], where C is the family of all subsets of θ that contain a closed unbounded set, and κ goes to θ [`limit_ultrapower_theta`]. C does not depend on κ, δ or V.
- **Comparison.** So of two such iterates of the same length θ, from possibly different κ, one is an initial part of the other [`limit_compare_theta`]. If all stages are well-founded, the measures of the two iterations agree on the common sets at a closed unbounded set of stages [`limit_agree_club`].
- **Two given measures.** Let κ ≤ κ′, δ ≥ κ⁺ of L[V] a limit, δ′ ≥ κ′⁺ of L[V′], V′ normal at δ′. Then some iterate of the first level sends κ to κ′ and has there the same measure as the second level, on the common sets [`PlainMeas.two_kappas`]. For shorter δ′ this can fail [`short_fails`†]; for shorter δ it can fail if κ = κ′ [`short_same_kappa`].

**Are the maps elementary?** They preserve formulas with bounded quantifiers, also with one existential quantifier in front [`map_sigma`]. They preserve all formulas if δ is an uncountable cardinal whose cofinality is not that of κ [`maps_elementary_card`]; in general they need not [`exists_bad`], and this can happen at cardinals δ, too, if V is normal at all levels and every set is in some L_d[V] [`inner_fails`].

**Small levels.** Below κ⁺ uniqueness fails. Let U be a normal measure on all subsets of κ, μ the κ⁺ of L[U]. A level L_d[W], W normal on κ at d, κ < d < κ⁺, with well-founded iterates, can *disagree* with U: a set in both levels is large for only one. There are such levels longer than each e < μ [`disagree_below`], and of length μ if μ has cofinality ω [`disagree_at_plus`]. If d ≥ μ, then W agrees with U on the common sets if and only if κ⁺ of L[W] is at most d [`agree_exact`].

If there is a normal measure on all subsets of some ordinal, there is a *countable* level L_d[V], V normal at d, with all iterates along well-orders well-founded and every element definable [`small_level`]. V can even be normal at d + 1, while no family that contains V is normal at d + 2 [`small_level_exact`]: there the truth relation of L_d[V] appears, and L_{d+2}[V] sees that κ is countable. Whether κ determines such a level is open; it does if Łoś's theorem holds for all formulas [`countable_unique`]. For a level below κ⁺ with well-founded iterates no measure on all subsets is asked: it exists if κ > ω and the first player has no winning strategy in certain filter games on κ [`exists_level_card`].

**What is standard** *(from memory, not looked up)*. Iterated ultrapowers of L[U], the club filter at θ, uniqueness and comparison are Kunen's, well-foundedness for countably complete measures is Gaifman's and Kunen's, and the same for short levels belongs to the theory of mice of Dodd and Jensen. Particular here, and perhaps only bookkeeping: all limits δ, and functions that are elements of the structure. For the levels J_δ[U] of the literature, see `STATE.md`; fine structure is not treated.

## 2. The points of an iterate, with order and sums

**The points.** Iterating along X gives a new point κᵢ for every i in X, the image of κ at stage i, called a *seed*. To study sums of points one needs no measurable cardinal: take a regular uncountable θ, the relations definable from < and +, and "contains a closed unbounded set" in place of "is in V". This filter decides all these relations [`sumDecided`]. Every point is then a finite sum of terms κᵢ·ω^β and ω^β with β < ω^ω [`all_named`], and one program compares two such sums, the same for all θ [`MainMeasSum.cmp_iff`]. The points ω^(ω^j) are called *marks*. An increasing map of the seeds moves the points along; such a map is a *shift*.

**The test.** A *pattern* is a number n with finitely many facts, each required to be true or to be false, about points x₁, …, xₙ. A *copy* is a tuple of points for which the facts are right. A *world* is an iterate along a well-order. A calculus, that is a class of patterns with their copies, passes the test [`Level.Passes`] if

1. a program decides which patterns have a copy;
2. each pattern with a copy has a least one, at every place at once;
3. a program compares the points of least copies;
4. two worlds agree on these comparisons;
5. the maps that carry copies to copies are exactly the intended ones, here the shifts.

The test does not judge the choice of patterns; patterns that name single points pass it for no good reason. So the project also asks either that every nonempty finite set of points is a copy of a pattern of the same size that determines what its copies look like [`Level.Types`] and that there are finitely many patterns of each size [`Level.Few`], or for a representation theorem for finite closed structures.

**All finite sets: fails.** Take order, sums, "x is 1", "x is 0, 1 or a seed", "x is indecomposable for sums", "x is a mark", products x·m by marks, and "consecutive marks". The points 2, 3, 7 and the points 3, 4, 5 have the same facts. A least copy would have to be 2, 3, z with z ≤ 5, but 4 = 2 + 2 and 5 = 2 + 3 are sums. So a pattern that determines everything can have no least copy [`typ_no_least`, `lab_not_least`]. What remains true: a program lists the finitely many minimal copies [`lab_front`].

**Closed sets: works.** A set S is **closed** [`MainMeasClos.Cl`] if it contains 0 and 1, with p = a + b (b indecomposable, a least possible) also a and b, and with an indecomposable p = x·m (m a mark, x least possible) also x and m. Every finite set lies in a finite closed one [`in_hull`]. Then:

- the calculus passes the test and has finitely many patterns of each size [`clos_passes`, `clos_few`];
- the copies of the patterns are exactly the finite closed sets; each belongs to one pattern, and two of them, also in different worlds, belong to the same pattern if and only if they are isomorphic for the eight relations [`clos_rep`];
- a finite structure is the pattern of a closed set if and only if it satisfies a fixed finite list of conditions about its places [`ax_iff`]; a pattern occurs along X if and only if X is infinite or has at least as many elements as the pattern has seeds [`axl_occurs_iff`];
- the minimal copies of any pattern are parts of the least copies of finitely many closed sets [`clos_names`].

*What a sceptic will say.* The list of conditions was read off the normal form of the points. "Is 1", "0, 1 or a seed", "indecomposable", "mark" and "consecutive" are given relations; nothing is claimed for order, sum and product alone. A point without a seed is a constant: some pattern has it at the same place in every copy [`clos_const`].

**Products** can be added, with less profit. The finite sets that contain 0, 1 and, with each point, its last parts for sums, products and powers have a representation theorem and pass the test [`pcl_rep`, `pcl_passes`], but as soon as a pattern contains a power of ω or of a seed by a mark, all its copies are the images of one copy under shifts [`pcl_rigid`]. **Membership** in place of order is too much: for some three formulas with bounded quantifiers no program decides which patterns built from them occur, in any iterate of a level with ω^δ = δ [`undecidable`].

**Strength** is low. The names over a linear order X form an order N(X); for X of type α its type is ω^(ω^ω·(1+α)) [`type_nor`]. For names, the following hold in every model of the weak theory RCA₀, also with nonstandard numbers: representation, the condition for occurrence, least copies, comparison, agreement and recovery [`WeakBase.rep_names`, `WeakBase.occ_names`, `WeakBase.leaD_ex`, `WeakBase.cmp_names`, `WeakBase.agree_names`, `WeakBase.rec_names`]. One sentence that says that every finite set of names lies in a copy of a pattern, together with occurrence, least copies, comparison, agreement and recovery, is derivable from the axioms of RCA₀ [`WeakBase.Syn.level_prv`]. So is a longer one, which also says that the copies are exactly the closed sets, that no new seeds are needed, that least copies of all patterns that occur exist exactly along good orders, and that a function on the order is determined by the shift that it gives [`WeakBase.Syn.full_prv`]. The completeness theorem for this language is proved in Lean [`WeakBase.Syn.prv_iff`]. It gives that a derivation exists; none is written down. Three statements beside the calculus need more, again in every model: that N(X) is a well-order if X is one, and that one function gives the least copies of all patterns, are each equivalent to ACA₀ [`WeakBase.wo_iff`, `WeakBase.ca_iff_clos`]; that every nonempty set of copies of a pattern has a minimal element is equivalent to the collection principle BΣ⁰₂ [`WeakBase.min_iff`]. Here patterns are closed. For parts of closed patterns the last statement is equivalent to ACA₀, even for the single pattern "x is a sum of two smaller ordinals" [`WeakBase.Clr.any_iff`, `WeakBase.Clr.one_iff`]; but that each copy has a minimal copy below it, and that each such pattern has only finitely many minimal copies along a well-order, still holds in every model of RCA₀ [`WeakBase.Clr.min_ex`, `WeakBase.Mif.min_list`]. This measures the notation. It says nothing about the measure or about well-founded iterates.

## 3. Moving maps

An increasing map of the indices gives a map between iterates, and on the points κ_x it is that map of indices. So take ordinals with their order as worlds, and let a pattern also say that a partial map between its points extends to an increasing map, a *mover*, of the world into itself or into a longer one. The difficulty is point 2 of the test, and the choice of patterns.

| Patterns | Test | Representation theorem | What they say |
|---|---|---|---|
| All patterns with movers | fails along every infinite ordinal: one mover on nine points is enough [`one_mover`, `oneMover_not_passes`]; a program lists the minimal copies [`movers_uniform`] | | too much for least copies |
| A class recognised by a program (`closedMovers`) | passes along infinite ordinals [`closedMovers_passes`] | no; not a closure of sets | along ω, nothing: least copies are 0, 1, …, m − 1 [`least_om`\*] |
| Closed sets: for x < y add the first point to which x cannot move while y stays (`mrp`) | passes [`mrp_passes`] | yes [`mrp_rep`] | which of two steps is larger, no more [`weak_orders`]; the closure is one of several |
| The same, with the maps in the patterns (`mmp`) | passes [`mmp_passes`] | yes [`mmp_rep`] | the same: the maps are labels, they add no condition on the copies [`mmp_expand`] |
| `mrp` with 0 and one named map S for all worlds, which acts on exponents by a strictly increasing h : ℕ → ℕ (`nmv`) | passes if and only if h is computable [`nmv_passes_iff`] | no; a pattern cannot say that a point is not a value of S | where S takes a point; S is given from outside |
| Closed sets for S = ω·ξ or S = β + ξ (`rep S`) | passes [`add_passes`, `mul_passes`] | yes [`closed_rep`] | also which points are not values of S; ω·ξ gives names that are missing without it [`mul_news`†] |
| Closed sets with "the first point that can stay when x goes to y" (`enx`) | passes [`enx_passes`†] | yes [`enx_rep`†] | also which exponents are successors and which are limits; the closure contains choices |

For `rep S` the closure has a description without patterns: a nonempty set is closed if and only if "is 0", "is a value of S" and "x < y, and x can go to every point z with x ≤ z < y while y stays" mean the same inside the set as in the world [`abs_iff`†]. It was found after the closure had been chosen, and the list of these three properties is a choice, too.

In the table, steps are those between neighbouring points of a closed set. A step has the form ω^ε, and movers compare the exponents ε.

**The ladder.** The passage from `mrp` to `enx` can be made general: a calculus of closed sets for the exponents, with names for the ordinals below γ, gives one for the points, with names below ω^γ [`lift`]. Repeated from order alone it names exactly the ordinals below ε₀ [`tower_names`], and the names are the hereditary Cantor normal forms [`tower_all`]. So this ladder leads to a known notation, and it was not continued. The bound ε₀ comes from the start, not from the step: from other starting calculi one gets further, also from worthless ones that list constants [`any_ceiling`†].

**Strength.** For `rep S` there is an analysis over RCA₀. ω·ξ adds nothing if the worlds are given as ω + Y, so that the map exists on the names: RCA₀ is enough for least copies, comparison and occurrence [`WeakBase.Omc.all_mul`] and for recovery by functions that are themselves sets of the model [`WeakBase.Omc.rec_mul`]; that it exists on the names over every infinite well-order is equivalent to ACA₀ [`WeakBase.ca_iff_mul`]. For β + ξ, all β together, least copies are equivalent to BΣ⁰₂, and one comparing set for each order and each β to IΣ⁰₂ [`WeakBase.lea_iff`, `WeakBase.cmp_iff`]. This holds in every model of RCA₀, and each of the three equivalences is a sentence derivable from its axioms [`WeakBase.Syn.mul_prv`, `WeakBase.Syn.lea_prv`, `WeakBase.Syn.cmp_prv`]. Here a pattern is given by a closed tuple of the same world. For β with a fixed number of terms RCA₀ is enough for both [`WeakBase.Hnd.all_fix`]. Minimal elements in sets of copies cost IΣ⁰₂, also without a named map [`WeakBase.Hnd.minB_iff`, `WeakBase.Hnd.min0_iff`]. The other calculi of this section were not examined.

## 4. What this cannot show

None of these calculi sees the measure: those of section 2 use a club filter that exists anyway, those of section 3 only order. For the points this is no accident. Let M_α be the iterate of L_δ[V] along α, with the points κ_x, x < α.

1. **From points, order and maps alone one gets statements about ordinals.** The points of all M_α, with their order and the maps given by increasing maps of indices, are isomorphic to the indices with theirs. So whatever is defined from these data, with any quantifiers over points and such maps, is the same for all κ, δ and V [`points_only`]. This is close to a tautology: it only says that the maps were chosen by their action on the indices. It shows that the calculi of section 3 are calculi of ordinals. It does not show that they are poor; Carlson's relations are statements about ordinals, too.
2. **Formulas with parameters see V, but not through the points.** If two tuples of points have the same order, a formula with bounded quantifiers and parameters from L_δ[V] holds for both or for neither, also in different iterates [`same_truth`]. This is the indiscernibility of the critical points. Which formulas hold does depend on V: for A ⊆ κ in L_δ[V], κ_x lies in the image of A if and only if A ∈ V [`param_iff`†]. But the answer is the same for every x. So such a calculus is the calculus of order together with a list of true formulas; the list contains all of V ∩ L_δ[V], and the diagrams add nothing to it. Without parameters even the list is the same for all κ, δ and V *(hand)*.
3. **Reflection does not help, for one relation.** Let x ⊑ y mean that every finite set of points below y can be pulled back below x by a map from a given class, with the points below x fixed and ⊑ itself respected. For every class of increasing maps that contains the identity and is closed under composition, the points in least copies form an initial segment of ε₀ with Carlson's relation ≤₁ [`rf_core`]. This gives nothing beyond his calculus with one relation. (The theorem is about maps of the indices; that it applies to the points is item 1.)

**Not excluded:** elements of the iterates that are not points; formulas with unbounded quantifiers; comparing κ_x with its index x, which depends on V but only says that x is in a certain closed unbounded set, below θ; embeddings of iterates that do not come from maps of the indices; two or more measures.

"The calculus passes the test" is no evidence of content. There is a calculus in which the map is only a colour of the points, and which passes the test with both conditions of section 2 [`blk_passes`†, `blk_types`†, `blk_few`†].

## 5. What is missing

- **A use.** A calculus should be needed for a theorem that does not mention it. The best candidate is a partition property. Put W = ω^(ω^ω), and call an increasing map of W^ω good if it fixes 1, respects sums and products by marks, and takes powers of W to powers of W. For each finite tuple p below W^ω and each colouring of tuples with finitely many colours there is a good map h such that all tuples h(g(p)), g good, have one colour [`ramsey_ord`†]. For the points of the iterate along ℕ this follows from the calculus of closed sets [`ramsey_nor`†], but the proof of `ramsey_ord` uses only Cantor normal forms and Ramsey's theorem. So the calculus is not needed. The reason seems general *(hand)*: in all calculi here the names and their order were known before the calculus.
- **Strength from both sides** for the calculi with moving maps, in Lean; and a derivation in RCA₀ that is written down, for closed sets (that one exists is known).
- **Section 1:** a short first level against a long second one for κ < κ′, known if κ′ has a normal measure on all its subsets and the iterate of length κ′ is well-founded [`short_to_measure`]; whether V = V′ in a collapse with κ′ = κ that leaves out ordinals below κ; disagreement at length μ of uncountable cofinality, μ < κ⁺; whether κ determines a countable level with definable elements.

**What a further calculus would need.** Not points alone, by section 4. Two ways are open and were stopped here without a result: values f(κ_x) of functions f from L_δ[V], with a theorem saying which functions give a calculus and what it sees of V; and patterns with sums and moving maps together, where a special class has least copies [`gen_least`†], but it is not known whether occurrence is decidable. A third way, two measures with maps between their iterates, has not been started. In each case the comparison of names should not be known beforehand, or the calculus will again be avoidable.

This page makes no statement about consistency strength. It claims no novelty: many of the theorems are known, or follow known methods, and are now checked by machine.
