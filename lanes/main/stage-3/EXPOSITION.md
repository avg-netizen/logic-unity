# One normal measure: what a finite calculus can and cannot say about its iterates

For a mathematician who knows ordinals and has heard of measurable cardinals. State of 24 December 2026.

A name in brackets is a theorem (in a few cases a definition) in Lean, in a module of `lean/LogicUnity/CrossRepo/`; names that begin with `WeakBase` are in the modules `RoadWeakBase*`, the others in `RoadCrossRootMain*`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem, *(standard)* a textbook fact quoted from memory. Each statement has had a second reader; for some the note of the reader names only the group of modules, not the theorem. All authors and all readers were sessions of one language model, Claude Opus 5.6; no outside reader has gone through any of this. The files `Names.lean`, `Names2.lean` and `NamesW.lean` in `lanes/main/agents-2026-12-23/page-read-2/scratch/` print the statement and the axioms of every name on this page. Where two modules use a name, section 1 means the one in `PlainMeas`. Most definitions and statements behind section 1 can be read alone: the files `RoadCrossRootMainPlain{Meas,More,Ale,Lal,Cla}.lean` import only mathlib and each other. More names, with hypotheses, are in `STATE.md`.

## 0. The question and the answer in short

**Asked.** Carlson's *patterns of resemblance* describe ordinals by finite diagrams: which diagrams occur is decidable, each has a least copy, and the points of least copies are names that a program compares *(source)*. Is there such a calculus for a measurable cardinal, whose diagrams speak about the maps between the iterated ultrapowers of one normal measure? It should say something about the measure, and it should be of use in a proof.

**Not proved.**

- No calculus here says anything about the measure. As long as a calculus speaks about the points alone, there is a reason (section 4).
- No theorem outside the subject has been found whose proof needs one of the calculi (section 5).
- Two kinds of calculus are open: one that also speaks about elements of the iterates that are not such points, and one with sums and moving maps together. Work on both was stopped. For the second, the class of all patterns is excluded, since no program decides which of them occur; smaller classes are open (section 5).
- Several questions about one measure are open; section 5 has four of them, ROADMAP.md the full list.
- That normal measures exist is never proved. It is a hypothesis wherever it is needed.

**Proved.** Two levels L_δ[V], L_δ′[V′] can be compared for all limit lengths, if their long iterates are well-founded (section 1). For the points of an iterate with order and sums there is a calculus of finite closed sets with a representation theorem, least copies and a comparison of names (section 2). For order and moving maps there are several (section 3).

**Refuted.** The calculus of *all* finite diagrams fails, for sums and for moving maps: some diagrams that occur have no least copy.

## 1. One measure

**Definitions.** Let V be a family of subsets of an ordinal κ. The levels L_α[V] are built like Gödel's constructible hierarchy, but the defining formulas may also ask whether a set is in V. We call V **normal at δ** if V is a normal measure on κ as far as L_δ[V] can see:

- V contains every final segment of κ and not the empty set;
- for subsets of κ in L_δ[V], V is closed under intersections of two sets and contains each set or its complement;
- if f : κ → κ is in L_δ[V] and f(ξ) < ξ for all ξ in a set of V, then f is constant on a set of V.

Think of δ > κ. A *normal measure on all subsets of κ* has these properties for all subsets of κ and all functions κ → κ; it is normal at every δ [`all_levels`]. κ has one if and only if κ is a measurable cardinal, in particular uncountable [`measurable_iff`]. Let κ⁺ be the next cardinal, and κ⁺ of L[V] the least ordinal above κ onto which no function in L[V] maps κ.

**From κ⁺ on, κ determines everything.** If V and V′ are normal on κ at κ⁺, then L_d[V] = L_d[V′] for every d, and V and V′ contain the same elements of this level [`one_measure_plus`]. This is the classical uniqueness theorem (Jech, *Set Theory*, 19.14(ii)), with the hypothesis at κ⁺ only.

**Condensation.** Let δ > κ be a limit, V normal at δ, X ⊆ L_δ[V]. Suppose that every true statement "there is y with φ(x, y)", x from X, φ with bounded quantifiers only, has a witness y in X. Then (X, ∈, V) is isomorphic to a level L_d[V′], V′ normal at d on some κ′ ≤ κ [`limit_condensation_normal`]. If κ ⊆ X, then κ′ = κ, and V′ and V have the same elements in this level. If κ′ < κ, they do not: κ′ is in V′ and not in V.

**Iterates.** The ultrapower of L_δ[V] by V consists of the functions on κ in L_δ[V], modulo "equal on a set of V". The step can be repeated along a well-order; at limits one takes direct limits. Let δ > κ be any limit, for example κ + ω, and V normal at δ.

- An iterate of each length exists and is unique up to isomorphism [`limit_iterates_exist`, `iterates_unique`]. It may be ill-founded. All are well-founded if V is a normal measure on all subsets of κ [`limit_iterates_wf`], or if δ ≥ κ⁺ of L[V] [`wf_long`].
- **A well-founded iterate is again a level** L_δ′[V′], up to isomorphism, with δ′ ≥ δ, V′ normal at δ′ on the image of κ [`limit_ultrapower_level`].
- **A long iterate forgets where it came from.** Let θ > δ be regular and uncountable. If the iterate of length θ is well-founded, it is L_δ′[C], where C is the family of all subsets of θ that contain a closed unbounded set, and κ goes to θ [`limit_ultrapower_theta`]. C does not depend on κ, δ or V.
- **Comparison.** So of two such iterates of the same length θ, from possibly different κ, one is an initial part of the other [`limit_compare_theta`]. If all stages are well-founded, the measures of the two iterations agree on the common sets at a closed unbounded set of stages [`limit_agree_club`].
- **Two given measures.** Let V be normal on κ at a limit δ ≥ κ⁺ of L[V], and V′ normal on κ′ ≥ κ at δ′ ≥ κ′⁺ of L[V′]. Then some iterate of the first level sends κ to κ′, and its measure agrees with V′ on the common sets [`PlainMeas.two_kappas`]. For shorter δ′ this can fail, even with a normal measure on all subsets as V: then no iterate sends κ to κ′ [`short_fails`]. For shorter δ it can fail if κ = κ′ [`short_same_kappa`].

**Are the maps elementary?** They preserve formulas with bounded quantifiers, also with one existential quantifier in front [`map_sigma`]. They preserve all formulas if δ is an uncountable cardinal whose cofinality is not that of κ [`maps_elementary_card`]; in general they need not: for every κ there is a δ > κ with ω^δ = δ at which the maps are elementary for no normal V [`exists_bad`]. If V is normal at all levels and every set is in some L_d[V], there are also cardinals δ at which they are not elementary [`inner_fails`].

**Small levels.** Below κ⁺ uniqueness fails. Let U be a normal measure on all subsets of κ, μ the κ⁺ of L[U]. A level L_d[W], W normal on κ at d, κ < d < κ⁺, with well-founded iterates, can *disagree* with U: a set in both levels is large for only one. For each e < μ there is one longer than e [`disagree_below`], and of length μ if μ has cofinality ω [`disagree_at_plus`]. If d ≥ μ and W is normal on κ at d, then W agrees with U on the common sets if and only if κ⁺ of L[W] is at most d [`agree_exact`].

If there is a normal measure on all subsets of some ordinal, there is a *countable* level L_d[V], V normal at d, with all iterates along well-orders well-founded and every element definable without parameters [`small_level`]. V can even be normal at d + 1, while no family that contains V is normal at d + 2 [`small_level_exact`]: there the truth relation of L_d[V] appears, and L_{d+2}[V] sees that κ is countable. Whether κ determines such a level is open; it does among the levels for whose iterates Łoś's theorem holds for all formulas [`countable_unique`]. A level of a length between κ and κ⁺ with well-founded iterates needs less than a measure on all subsets: it exists if κ is an uncountable cardinal and the first player has no winning strategy in certain filter games on κ of length below κ⁺ [`exists_level_card`].

**What is standard** *(from memory, not looked up)*. Iterated ultrapowers of L[U], the club filter at θ, uniqueness and comparison are Kunen's, well-foundedness for countably complete measures is Gaifman's and Kunen's, and the same for short levels belongs to the theory of mice of Dodd and Jensen. Particular here, and perhaps only bookkeeping: all limits δ, and functions that are elements of the structure. For the levels J_δ[U] of the literature, see `STATE.md`; fine structure is not treated.

## 2. The points of an iterate, with order and sums

**The points.** Iterating along X gives a new point κᵢ for every i in X, the image of κ at stage i, called a *seed*. In sections 3 and 4 it is written κ_x, x the index. To study sums of points one needs no measurable cardinal: take a regular uncountable θ, the relations definable from < and +, and "contains a closed unbounded set" in place of "is in V". This filter decides all these relations [`sumDecided`]. Every point is then a finite sum of terms κᵢ·ω^β and ω^β with β < ω^ω [`all_named`], and one program compares two such sums, the same for all θ and all X [`MainMeasSum.cmp_iff`]. The points ω^(ω^j) are called *marks*. An increasing map of the seeds moves the points along; such a map is a *shift*.

**The test.** A *pattern* is a number n with finitely many facts, each required to be true or to be false, about points x₁, …, xₙ. A *copy* is a tuple of points for which the facts are right. A *world* is an iterate along a well-order. A calculus, that is a class of patterns with their copies, passes the test [`Level.Passes`] if

1. a program decides which patterns have a copy;
2. each pattern with a copy has a least one, at every place at once;
3. a program compares the points of least copies;
4. two worlds agree on these comparisons;
5. the maps that carry copies to copies are exactly the intended ones, here the shifts.

The five points are asked for all worlds. The test does not judge the choice of patterns; patterns that only name single points can pass it, too. So the project also asks either that every nonempty finite set of points is a copy of a pattern of the same size that determines what its copies look like [`Level.Types`] and that there are finitely many patterns of each size [`Level.Few`], or for a representation theorem for finite closed structures.

**All finite sets: fails.** Take order, sums, "x is 1", "x is 0, 1 or a seed", "x is indecomposable for sums", "x is a mark", products x·m by marks, and "consecutive marks". The points 2, 3, 7 and the points 3, 4, 5 have the same facts. A least copy would have to be 2, 3, z with z ≤ 5, but 4 = 2 + 2 and 5 = 2 + 3 are sums. So the pattern of these facts has copies and no least one, and this happens in every world [`typ_no_least`, `lab_not_least`]. What remains true: each pattern has finitely many minimal copies, and a program lists them [`lab_front`].

**Closed sets: works.** A set S is **closed** [`MainMeasClos.Cl`] if it contains 0 and 1, with p = a + b (b indecomposable, a least possible) also a and b, and with an indecomposable p = x·m (m a mark, x least possible) also x and m. Every finite set lies in a finite closed one [`in_hull`]. Then:

- the calculus passes the test and has finitely many patterns of each size [`clos_passes`, `clos_few`];
- the copies of the patterns are exactly the finite closed sets; each belongs to one pattern, and two of them, also in different worlds, belong to the same pattern if and only if they are isomorphic for the eight relations just listed [`clos_rep`];
- a finite structure is the pattern of a closed set if and only if it satisfies a fixed finite list of conditions about its places [`ax_iff`]; a pattern occurs along X if and only if X is infinite or has at least as many elements as the pattern has seeds [`axl_occurs_iff`];
- the minimal copies of any pattern, closed or not, are parts of the least copies of finitely many closed sets [`clos_names`].

*What a sceptic will say.* The list of conditions was read off the normal form of the points. "Is 1", "0, 1 or a seed", "indecomposable", "mark" and "consecutive" are given relations; nothing is claimed for order, sum and product alone. A point without a seed is a constant: some pattern has it at the same place in every copy [`clos_const`].

**Products** can be added, with less profit. The finite sets that contain 0, 1 and, with each point, its last parts for sums, products and powers have a representation theorem and pass the test [`pcl_rep`, `pcl_passes`], but as soon as a pattern contains a power of ω or of a seed whose exponent is a mark, all its copies are the images of one copy under shifts [`pcl_rigid`]. **Membership** in place of order is too much: for some three formulas with bounded quantifiers no program decides which patterns built from them occur, in any iterate of a level L_δ[V] with V normal at δ and ω^δ = δ [`undecidable`].

**Strength** is low. The names over a linear order X form an order N(X); if X is a well-order of type α, its type is ω^(ω^ω·(1+α)) [`type_nor`]. Take the names alone, and RCA₀, the usual weak base theory of reverse mathematics; its sets are, roughly, those that a program decides from given sets. Representation, occurrence, least copies, comparison, agreement and recovery hold in every model of RCA₀ [`WeakBase.rep_names`, `WeakBase.occ_names`, `WeakBase.leaD_ex`, `WeakBase.cmp_names`, `WeakBase.agree_names`, `WeakBase.rec_names`], and one sentence that says all this is derivable from its axioms [`WeakBase.Syn.level_prv`, a longer one `WeakBase.Syn.full_prv`]. Lean proves that a derivation exists; none is written down. Four statements beside the calculus are each equivalent, over RCA₀, to a stronger principle:

- for every well-order X, N(X) is a well-order: ACA₀ [`WeakBase.wo_iff`];
- over every well-order one function gives the least copies of all patterns: ACA₀ [`WeakBase.ca_iff_clos`];
- over every well-order each nonempty set of copies of a pattern has a minimal element: the collection principle BΣ⁰₂ [`WeakBase.min_iff`];
- the same for every list of facts, closed or not: ACA₀ [`WeakBase.Clr.any_iff`].

The words are explained, and more is stated, in `lanes/main/weak-base/EXPOSITION.md`, sections 1 and 3. This measures the notation. It says nothing about the measure or about well-founded iterates.

## 3. Moving maps

An increasing map of the indices gives a map between iterates, and on the points κ_x it is that map of indices. So take ordinals with their order as worlds, and let a pattern also say that a partial map between its points extends to an increasing map, a *mover*, of the world into itself or into a longer one. A point *can go to z while y stays* if some mover does this. The difficulty is point 2 of the test, and the choice of patterns.

| Patterns | Test | Representation theorem | What they say |
|---|---|---|---|
| All patterns with movers | fails along every infinite ordinal: one mover on nine points is enough [`one_mover`, `oneMover_not_passes`]; a program lists the minimal copies, given a finite code of the ordinal [`movers_uniform`] | | too much for least copies |
| A class recognised by a program (`closedMovers`) | passes along infinite ordinals [`closedMovers_passes`] | no; not a closure of sets | along ω, nothing: least copies are 0, 1, …, m − 1 [`least_om`] |
| Closed sets: for x < y add the first point up to y to which x cannot go while y stays (`mrp`) | passes [`mrp_passes`] | yes [`mrp_rep`] | which of two steps is larger, no more [`weak_orders`]; the closure is one of several |
| The same, with the maps in the patterns (`mmp`) | passes [`mmp_passes`] | yes [`mmp_rep`] | the same: the maps are labels, they add no condition on the copies [`mmp_expand`] |
| `mrp` with 0 and one named map S for all worlds, which changes the finite exponents by a strictly increasing h : ℕ → ℕ, keeps the infinite ones, and may add a fixed β < ω^ω in front (`nmv`) | passes if and only if h is computable [`nmv_passes_iff`] | no; a pattern cannot say that a point is not a value of S | where S takes a point; S is given from outside |
| Closed sets for S = ω·ξ or S = β + ξ (`rep S`) | passes [`add_passes`, `mul_passes`] | yes [`closed_rep`] | also which points are not values of S; along every α > ω^ω, ω·ξ gives names that are missing without it [`mul_news`] |
| Closed sets with "the first point that can stay when x goes to y" (`enx`) | passes [`enx_passes`] | yes [`enx_rep`] | also which exponents are successors and which are limits; the closure contains choices |

In the table, steps are those between neighbouring points of a closed set. A step has the form ω^ε, and movers compare the exponents ε.

For `rep S` the closure has a description without patterns: a nonempty set is closed if and only if "is 0", "is a value of S" and "x < y, and x can go to every point z with x ≤ z < y while y stays" mean the same inside the set as in the world [`abs_iff`]. It was found after the closure had been chosen, and the list of these three properties is a choice, too.

**The ladder.** The passage from `mrp` to `enx` can be made general: a calculus of closed sets for the exponents, with names for the ordinals below γ, gives one for the points, with names for the ordinals below ω^γ [`lift`]. Repeated from order alone it names exactly the ordinals below ε₀ [`tower_names`], and the names are the hereditary Cantor normal forms [`tower_all`]. So this ladder leads to a known notation, and it was not continued. The bound ε₀ comes from the start, not from the step. If the ordinals below an infinite ρ can be listed without repetition so that a primitive recursive program compares them, some calculus of closed sets passes the test and names exactly the ordinals below ω + ρ + ω [`any_ceiling`]; for ρ = ε₀ there is such a list *(hand)*. This calculus is worthless: the points below ω + ρ are constants, and their names are those of the list.

**Strength.** Of the calculi in the table only `rep S` has been examined over RCA₀, with S(ξ) = β + ξ or ω·ξ given by arithmetic on names, and a pattern given by a closed set in some world. For ω·ξ the worlds are ω^(ω + Y), so that the map exists on the names; that it exists over every infinite well-order is equivalent to ACA₀ [`WeakBase.ca_iff_mul`].

- Representation, and recovery by functions that are sets of the model, hold in every model of RCA₀, for both maps [`WeakBase.Omr.rep_mul`, `WeakBase.Omr.rep_add`, `WeakBase.Omc.rec_mul`, `WeakBase.Omc.rec_add`].
- For ω·ξ the same is true of least copies, comparison and occurrence [`WeakBase.Omc.all_mul`].
- For β + ξ, all β together, least copies are equivalent to BΣ⁰₂ [`WeakBase.lea_iff`], and one comparing set for each well-order and each β to the induction principle IΣ⁰₂ [`WeakBase.cmp_iff`]. For β with a fixed number of terms RCA₀ is enough for both [`WeakBase.Hnd.all_fix`].
- Minimal elements in sets of copies are equivalent to IΣ⁰₂ for both maps, and also for S(ξ) = ξ [`WeakBase.Omc.minM_iff`, `WeakBase.Hnd.minB_iff`, `WeakBase.Hnd.min0_iff`].

The tables with all rows and the derivable sentences are in `lanes/main/weak-base/EXPOSITION.md`, section 4. For the calculi whose patterns speak about movers nothing is proved over RCA₀.

## 4. What this cannot show

None of these calculi sees the measure: those of section 2 use a club filter that exists anyway, those of section 3 only order. For the points this is no accident. Let M_α be the iterate of L_δ[V] along α, with the points κ_x, x < α.

1. **From points, order and maps alone one gets statements about ordinals.** The points of all M_α, with their order and the maps given by increasing maps of indices, are isomorphic to the indices x < α with theirs. So whatever is defined from these data, with any quantifiers over points and such maps, is the same for all κ, δ and V [`points_only`]. This is close to a tautology: it only says that the maps were chosen by their action on the indices. It shows that the calculi of section 3 are calculi of ordinals. It does not show that they are poor; Carlson's relations are statements about ordinals, too.
2. **Formulas with parameters see V, but not through the points.** If two tuples of points have the same order, a formula with bounded quantifiers and parameters from L_δ[V] holds for both or for neither, also in different iterates [`same_truth`]. This is the indiscernibility of the critical points. Which formulas hold does depend on V: for A ⊆ κ in L_δ[V], κ_x lies in the image of A if and only if A ∈ V [`param_iff`]. But the answer is the same for every x. So such a calculus is the calculus of order together with a list of true formulas; the list contains all of V ∩ L_δ[V], and the diagrams add nothing to it. Without parameters even the list is the same for all κ, δ and V *(hand)*.
3. **Reflection does not help, for one relation.** Let x ⊑ y mean that x ≤ y and every finite set of points below y can be pulled back below x by a map from a given class, with the points below x fixed and ⊑ itself respected. For every class of increasing maps that contains the identity and is closed under composition, the points in least copies, with < and ⊑, are isomorphic to an initial segment of ε₀ with < and Carlson's relation ≤₁ [`rf_core`]. This gives nothing beyond his calculus with one relation. The theorem is about maps of the indices; that it applies to the points is item 1.

**Not excluded:** elements of the iterates that are not points; formulas with unbounded quantifiers; comparing κ_x with its index x, which depends on V but only says that x is in a certain closed unbounded set, below θ; embeddings of iterates that do not come from maps of the indices; two or more measures.

"The calculus passes the test" is no evidence of content. There is a calculus in which the map is only a colour of the points, and which passes the test with both conditions of section 2 [`blk_passes`, `blk_types`, `blk_few`].

## 5. What is missing

- **A use.** A calculus should be needed for a theorem that does not mention it. The best candidate is a partition property. Put W = ω^(ω^ω), and call an increasing map of W^ω good if it fixes 1, respects sums and products by marks, and takes powers of W to powers of W. For each finite tuple p below W^ω and each colouring of tuples with finitely many colours there is a good map h such that all tuples h(g(p)), g good, have one colour [`ramsey_ord`]. For the points of the iterate along ℕ this follows from the calculus of closed sets [`ramsey_nor`], but the proof of `ramsey_ord` uses only Cantor normal forms and Ramsey's theorem. So the calculus is not needed. The reason seems general *(hand)*: in all calculi here the names and their order were known before the calculus.
- **Strength** over RCA₀ of the calculi whose patterns speak about movers; and a derivation in RCA₀ that is written down, for closed sets.
- **One measure**, four questions:
  - *A short first level against a long second one, κ < κ′.* It is known if κ′ has a normal measure on all its subsets, δ′ ≥ κ′⁺ of L[V′], and the iterate of length κ′ is well-founded [`short_to_measure`].
  - *Condensation.* If κ′ = κ, but X leaves out ordinals below κ, do V′ and V agree on the common sets?
  - *Small levels.* Is there disagreement at length μ if μ < κ⁺ has uncountable cofinality?
  - *Countable levels.* Does κ determine a countable level with well-founded iterates and definable elements?

**What a further calculus would need.** Not points alone, by section 4. Two ways are open and were stopped here without a result: values f(κ_x) of functions f from L_δ[V], with a theorem saying which functions give a calculus and what it sees of V; and patterns with sums and moving maps together, where a special class has least copies [`gen_least`], but no program decides for all patterns whether they occur along ω: whether a system of polynomial equations has a solution in positive integers can be read off from such a pattern [`compile_iff_nat`, by Gemini, second reader N:check-meas-omega], and by a theorem of Matiyasevich, Robinson, Davis and Putnam, quoted here, no program decides this *(the last step by hand)*. Three moving maps are already enough for this [`compile3_iff_nat`, by Gemini, second reader N:integrate-gemini-2]. So this way is open for smaller classes of patterns only. For patterns with one moving map a program decides it, also when the map acts on sums *(by hand, Presburger's theorem quoted, N:measure-small-class; second reading by Gemini)*; the main part, that every copy lies above one with seeds under a computed bound, is in Lean [`oneMover_shrink_bounded_seeds`, by Gemini, second reader N:integrate-gemini-5]; these patterns have no least copies in general. For two moving maps the question is open. A third way, two measures with maps between their iterates, has not been started. In each case the comparison of names should not be known beforehand, or the calculus will again be avoidable.

This page makes no statement about consistency strength. It claims no novelty: many of the theorems are known, or follow known methods, and are now checked by machine.
