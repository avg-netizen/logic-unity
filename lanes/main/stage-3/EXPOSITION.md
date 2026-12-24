# One normal measure: levels, iterates, and finite calculi for the points of an iterate

For a mathematician who knows ordinals and has heard of measurable cardinals. State of 23 December 2026.

A name in brackets is a theorem in Lean, in a module of `lean/LogicUnity/CrossRepo/`. *(Hand)* marks an argument that Lean has not checked, *(source)* a quoted theorem. A dagger † marks theorems whose statements only their author and the writer of this page have read. Two files print the statement and the axioms of every name on this page: `Names.lean` and `Names2.lean` in `lanes/main/agents-2026-12-23/roadmap-short/scratch/`. Where two modules use a name, section 1 means the one in `PlainMeas`. The definitions and statements of section 1 can be read alone: `RoadCrossRootMainPlainMeas.lean`, `RoadCrossRootMainPlainMore.lean` and, for J-levels and measurable cardinals, `RoadCrossRootMainPlainJ.lean` import only mathlib and each other. More names, with hypotheses, are in `STATE.md`.

## 1. One measure

**Definitions.** Let V be a family of subsets of an ordinal κ. The levels L_α[V] are built like Gödel's constructible hierarchy, but the defining formulas may also ask whether a set is in V. We call V **normal at δ** if V is a normal measure on κ as far as L_δ[V] can see. That is:

- V contains every final segment of κ and not the empty set;
- for subsets of κ in L_δ[V], V is closed under intersections of two sets and contains each set or its complement;
- if f : κ → κ is in L_δ[V] and f(ξ) < ξ for all ξ in a set of V, then f is constant on a set of V.

For δ ≤ κ this says little, so think of δ > κ. A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]. An ordinal κ has one if and only if κ is a measurable cardinal: uncountable, with a nonprincipal ultrafilter closed under intersections of fewer than κ sets [`measurable_iff`†]. Nothing here proves that such measures exist. The theorems say what follows if V is normal at δ.

**From κ⁺ on, κ determines everything.** Let κ⁺ be the next cardinal after κ. If V is normal at κ⁺, it is normal at every δ [`PlainMeas.normal_up`]. If V and V′ are both normal on κ at κ⁺, then L_d[V] = L_d[V′] for every d, and V and V′ contain the same elements of this level [`one_measure_plus`]. Sets outside all levels are not compared. This is the classical uniqueness theorem (Jech, *Set Theory*, 19.14(ii)), with the hypothesis at κ⁺ only.

**Condensation.** Let δ > κ be a limit, and let X ⊆ L_δ[V] contain all ordinals ≤ κ. Suppose that every true statement "there is y with φ(x, y)", x from X, φ with bounded quantifiers only, has a witness in X. Then (X, ∈, V) is isomorphic to a level L_d[V] with κ < d ≤ δ, for the same V [`PlainMeas.limit_condensation_same`†]. Here V may be any family of subsets of κ. If V is normal at the limit δ, any X with such witnesses is isomorphic to a level L_d[V′], V′ normal at d on some κ′ ≤ κ [`limit_condensation_normal`†]; V′ is V there if κ ⊆ X, not if κ′ < κ.

**Iterates.** The ultrapower of L_δ[V] by V consists of the functions on κ in L_δ[V], modulo "equal on a set of V". The step can be repeated; at limits one takes direct limits. Let δ > κ have the form ω^(ω^a), a a limit; all uncountable cardinals have it. The *length* of an iterate is a well-order here; along other linear orders iterates exist and are unique as well, from a plain definition that covers all orders [`iterates_exist_all`†, `iterates_unique_all`†]. For V normal at δ:

- An iterate of each length exists [`level_iterates_exist`], and it is unique up to isomorphism [`iterates_unique`]. It may be ill-founded. All iterates are well-founded if V is a normal measure on all subsets of κ [`level_iterates_wf`]. For an uncountable cardinal δ it is enough that V is normal at some regular cardinal μ ≥ δ [`iterates_wf`].
- **A well-founded iterate is again a level**: it is L_δ′[V′] with δ′ ≥ δ, V′ normal at δ′ on the image κ′ of κ [`ultrapower_level`].
- **A long iterate forgets where it came from.** Let θ > δ be regular and uncountable. If the iterate of length θ is well-founded, it is L_δ′[C], where C is the family of all subsets of θ that contain a closed unbounded set, and κ goes to θ [`ultrapower_theta`]. C does not depend on κ, δ or V.
- **Comparison.** So of two such iterates of the same length θ, from possibly different κ, one is an initial part of the other [`compare_theta`]. This gives the case of two ordinals (19.14(iii)): for κ ≤ κ′ and levels at large regular cardinals, some iterate of the first structure sends κ to κ′ and has there the same measure as the second, on the common sets [`two_ordinals`]. For any ordinals κ ≤ κ′ a limit δ ≥ κ⁺ and any δ′ ≥ κ′⁺ are enough [`PlainMeas.two_kappas`†]. For shorter δ′ it can fail [`short_fails`†]; for shorter δ it can fail if κ = κ′ [`short_same_kappa`†].

The first theorem in each of these four points holds for every limit δ > κ, for example κ + ω [`limit_iterates_exist`, `limit_ultrapower_level`, `limit_ultrapower_theta`, `limit_compare_theta`]. Moreover, if all stages of two iterations of length θ are well-founded, their measures agree on the common sets at the stages in a closed unbounded set [`limit_agree_club`].

**Are the maps elementary?** If ω^δ = δ, the maps of the iteration preserve formulas with bounded quantifiers, also with one existential quantifier in front [`map_sigma`]. They preserve all formulas if δ is an uncountable cardinal whose cofinality is not that of κ [`maps_elementary_card`]. For cardinals δ > κ of the same cofinality this can fail: at each ℵ_{α+κ}, α ≥ κ, if V is normal at all levels and every set is in some L_d[V] [`inner_fails`]. It holds if no L_d[V] contains a nondecreasing unbounded function κ → δ [`reg_los`]. In general it can fail: for every κ > 0 there is one δ > κ with ω^δ = δ at which the map into the iterate is not elementary, for every normal V and every nonempty length [`exists_bad`].

**Small levels.** Below κ⁺ uniqueness fails. Let U be a normal measure on all subsets of κ. L_d[W] is *small* at ξ if ξ < d < ξ⁺, W is normal on ξ at d, and iterates along well-orders are well-founded. At almost all ξ < κ, and some countable ξ, two small levels *disagree*: a set in both is large for only one [`levels_disagree_ae`, `levels_disagree_countable`]. Let μ be κ⁺ of L[U], the least ordinal above κ onto which no function in L[U] maps κ. At κ, |μ| many small levels disagree with U and each other [`disagree_plus_l`]; for each e < μ some small level longer than e disagrees with U [`disagree_below`]. If W is normal on κ at d ≥ μ, it agrees with U on common sets iff κ⁺ of L[W] is at most d [`agree_exact`]. If μ has cofinality ω, some small level of length μ disagrees with U [`disagree_at_plus`]; uncountable cofinality, μ < κ⁺, is open.

If there is a normal measure on all subsets of some ordinal, then there is one *countable* level L_d[V], ω^d = d, with V normal at d, all iterates along well-orders well-founded, and every element definable without parameters [`small_level`]. Two more clauses of the theorem hold for every countable κ > 0 anyway [`no_normal_countable`, `tails_countable`]. The example is the collapse of a countable part of a large level, so it does not avoid the large cardinal.

Such a level ends abruptly. It can be chosen so that V is still normal at d + 1, while no family that contains V is normal at d + 2 or later [`small_level_exact`]. The reason: the truth relation of L_d[V] appears in L_{d+2}[V] and not before [`truth_mem`, `truth_not`]. With it one can list the definitions, so L_{d+2}[V] sees that κ is countable. Among countable levels with these properties (names from finitely many parameters are allowed) in which Łoś's theorem holds for all formulas, κ determines the level [`countable_unique`]. The maps into the iterates then preserve all formulas. This hypothesis is used in the proof, and it does not hold for all levels with definable elements [`no_unif_level`].

**Less than a measure.** An ample supply of filters is enough for a level below κ⁺ with well-founded iterates: it exists if κ > ω and the first player has no winning strategy in certain filter games on κ of the lengths below κ⁺ [`exists_level_card`], and this follows from a normal ideal whose positive sets are sufficiently distributive [`exists_level_ideal`]. Foreman, Magidor and Zeman (arXiv 2009.04074, Theorem 1.5) construct such ideals on a κ that is not measurable *(source; the construction was not checked)*. This does not lower the consistency strength: forcing with the positive sets makes κ measurable *(hand)*.

## 2. Finite calculi for the points of an iterate

**The question.** The points of an iterate are infinite objects. Can one compute with finite descriptions of them, and what do these descriptions determine? For this one needs no measurable cardinal. Take a regular uncountable θ, the relations definable from < and +, and "contains a closed unbounded set" in place of "is in V". This filter decides all these relations [`sumDecided`], so iterates along any linear order X can be formed.

**The points.** Every i in X gives a new point κᵢ, called a *seed*; a seed lies above everything built from smaller seeds. Every point is a finite sum of terms κᵢ·ω^β and ω^β with β < ω^ω [`all_named`]. The order of two such sums is computed by one program from the order of the seeds, the same for all θ [`MainMeasSum.cmp_iff`]. The points ω^(ω^j), j = 0, 1, 2, …, are called *marks*. An increasing map of the seeds moves the points along; such a map of points is a *shift*.

**The test.** A *pattern* is a number n with finitely many facts, each required to be true or to be false, about points x₁, …, xₙ. A *copy* is a tuple of points for which the facts are right. A *world* is an iterate along a well-order. A calculus, that is a class of patterns with their copies, passes the test [`Level.Passes`] if

1. a program decides which patterns have a copy;
2. each pattern with a copy has a least one, at every place at once;
3. a program compares the points of least copies;
4. two worlds agree on these comparisons;
5. the maps that carry copies to copies are exactly the intended ones, here the shifts.

The test does not judge the choice of patterns. Patterns that name single points pass it for no good reason. Two conditions exclude such tricks. **B** [`Level.Types`]: every nonempty finite set of points is a copy of a pattern of the same size that determines what its copies look like. **F** [`Level.Few`]: there are finitely many patterns of each size, up to having the same copies. The project calls a calculus finished only if it has B and F, or a representation theorem for finite closed structures, and in addition the items of section 3.

| Calculus | Test | B | F |
|---|---|---|---|
| Order alone; patterns are lists of names | passes [`order_passes`] | no [`order_not_types`] | no [`order_not_few`] |
| Order, sums, one relation x·ω^(ω^j) = y for each j; points decomposed into indecomposable ones | passes [`decomp_passes`] | no *(hand)* | no [`decomp_not_few`] |
| The same with finitely many relations | passes [`fin_passes`, `fin_lang`] | no [`fin_not_types`\*] | yes [`fin_few`\*] |
| These relations, **all** patterns | fails: no least copies [`lab_not_least`] | yes [`lab_types`] | yes [`lab_few`] |
| These relations, **closed sets** | passes [`clos_passes`] | for closed sets only [`clos_types`, `clos_not_types`] | yes [`clos_few`] |
| Order, sums, products | passes [`prd_passes`, `prd_lang`] | not examined | yes [`prd_few`] |
| Order and moving maps | passes [`closedMovers_passes`] | no [`closedMovers_not_types`] | yes [`closedMovers_few`†] |
| Order, relations defined from moving maps, **closed sets** | passes [`mrp_passes`†] | no [`mrp_not_types`†] | yes [`mrp_few`†] |

(A star after a name: proved for this page, in `Extra.lean` beside `Names.lean`.) From the third to the fifth row the language has eight relations: x < y; x + y = z; x is 1; x is *basic*, that is 0, 1 or a seed (the modules say "closed"); x is indecomposable for sums; x is a mark; x·m = y for a mark m; and x, y are consecutive in the sequence 1, ω, ω^ω, ω^(ω²), ….

**Why not all finite sets?** The points 2, 3, 7 and the points 3, 4, 5 have the same facts: none is basic, indecomposable or a mark, and no sum of two is among them. A least copy would have to be 2, 3, z with z ≤ 5. But 4 = 2 + 2 and 5 = 2 + 3 are sums. So in this language a pattern that determines everything can have no least copy [`typ_no_least`]. For the bare order this does not happen, but that calculus is empty of content; it passes also for an order that is no well-order [`line_rat`]. What remains true for all patterns: a program lists the finitely many minimal copies [`lab_front`].

**Closed sets.** The way out is to admit only sets that contain the parts of their points. A set S is **closed** [`MainMeasClos.Cl`] if it contains 0 and 1, and with p = a + b (b indecomposable, a least possible) also a and b, and with an indecomposable p = x·m (m a mark, x least possible) also x and m. Every finite set lies in a finite closed one [`in_hull`]. Then:

- **Representation.** The copies of the patterns are exactly the finite closed sets. Each belongs to exactly one pattern, and two of them, also in different worlds, belong to the same pattern if and only if they are isomorphic for the eight relations [`clos_rep`].
- **Axioms.** A finite structure is the pattern of a closed set if and only if it satisfies a fixed finite list of first-order conditions about its places: 17 conditions, and two on the way it is written down [`ax_iff`, `ax_rep`]. Such a pattern has a copy along a well-order X if and only if X is infinite or has at least as many elements as the pattern has basic points above 1 [`axl_occurs_iff`].
- **Smaller sets.** The pattern of a closed set determines all facts about its subsets [`clos_sub`]. The minimal copies of an arbitrary pattern are the corresponding parts of the least copies of finitely many closed sets [`clos_names`].

*What a sceptic will say.*

- The list of axioms was read off the normal form of the points. "Basic", "is 1", "indecomposable", "mark" and "consecutive" are taken as given relations; the theorem is not claimed for order, sum and product alone.
- Every point without a seed is a constant: some pattern has this point at the same place in every copy [`clos_const`]. The fifth demand has content for the seeds only.
- That a finite list settles which structures occur is no sign of strength.
- The minimal copies in the last item are not found in a new way; the list of closed sets is computed from them.

**Products.** Multiplication can be added. The points are then the finite sums of powers ω^p, p a point as before [`times_named`, `times_point`]. A calculus with seven relations passes the test for a restricted class of patterns. For recovery, sums, products, powers x^m by marks m, and "x is ω or a seed" are enough [`four_iff`]. None of these four can be dropped from the list, the last one if there is a seed [`prd_need`]. The restrictions look artificial: a pattern with powers must contain ω, ω^ω and ω^(ω^ω), and without the last a least copy can be missing [`omega_needed`].

**Closed sets with products** say little more than names: as soon as a pattern contains a power x^m of a letter by a mark, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`]. Without such a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`]. With this reservation the theorem is as for sums: the patterns represent exactly the finite sets that contain 0, 1 and, with each point, its last parts for sums, products and powers, and they pass the test [`pcl_rep`, `pcl_passes`]. That only shifts remain is due to the relation "x is ω or a seed". With "x = ω" in its place, and no closure under powers, the test is passed only for a larger class of intended maps, κᵢ ↦ κⱼ^(ω^β) with j increasing in i and any β < ω^ω [`frl_passes`†, `move_iff`†]. The least copies then contain no seeds [`frl_seedless`†], so these patterns do not see the measure.

**How long is the order of the names?** The names over a linear order X, compared as above, form an order N(X). The points of the iterate along X are this order, whatever θ is [`Nor.iter`]. N(X) is a well-order if and only if X is [`MainMeasOt.wf_iff`]. For X of type α its type is ω^(ω^ω·(1+α)) [`type_nor`]. There are order-preserving maps from ω^X into N(X) and from N(X) into ω^(ω^(ω+X)), given by programs that work for every X [`MainMeasOt.down`, `MainMeasOt.up`]. So "if X is a well-order, so is N(X)" is as strong as the same statement for ω^X, which over the weak base theory RCA₀ is equivalent to ACA₀ (Girard, Hirst) *(source, read in later papers)*. For N(X) the equivalence is also proved directly, in every model of RCA₀ [`WeakBase.wo_iff`†]. **This measures the notation, and it is low**; it says nothing about the measure or about well-founded iterates. The theorems on closed sets are weaker still (section 3).

**Moving maps.** A pattern may also say that a partial map between its points extends to an increasing map of the world into itself. Here the worlds are ordinals with their order only.

- Which patterns occur now depends on the index order: "move a up to b and fix c, for a < b < c" has a copy along ω^ω and none along ω [`not_along_nat`].
- One map on nine points is enough to destroy least copies along every infinite ordinal [`one_mover`].
- A class of patterns, recognised by a program, passes the test [`closedMovers_passes`], and every copy of any pattern is part of a copy of one in the class [`MainMeasBoth.fill`]. Along ω this says nothing: there the least copy of a pattern with m points is 0, 1, …, m − 1 [`least_om`\*]. The intended maps are not all increasing maps but those that commute, on finite sets, with increasing maps of the worlds [`follows_iff`]; this is close to restating the demand.
- For all patterns, one program lists the minimal copies along any infinite ordinal, given by a code [`movers_uniform`]; the search is too large to run.
- Maps into longer orders give a closure: for x < y add the first point to which x cannot move while y stays. The finite closed sets have a representation theorem [`mrp_rep`†]. Their patterns decide which maps exist [`moves_pattern`†] but do not contain them.

**Membership** in place of order is too much: there are three formulas with bounded quantifiers such that no program decides which patterns built from them occur, in any iterate of any L_δ[V] with V normal at δ, κ < δ and ω^δ = δ [`undecidable`].

## 3. What is missing

For a finished calculus:

1. **Strength**, for the theorems and not only for the names. For closed sets with sums the answer is low: representation and the five demands, stated for names, hold in every model of RCA₀, also with nonstandard numbers [`WeakBase.rep_names`†, `WeakBase.occ_names`†, `WeakBase.leaD_ex`†, `WeakBase.cmp_names`†, `WeakBase.agree_names`†, `WeakBase.rec_names`†]. By the completeness theorem they are then provable in RCA₀; this last step is not in Lean. None of them needs a well-order [`every_order`†, `good_order`†]. Two statements outside the test need more, for countable well-orders X given by their order relation alone: that one function gives the least copies of all patterns is equivalent to ACA₀ [`WeakBase.ca_iff_clos`†]; that, for every pattern, every nonempty set of copies has a minimal element, to the collection principle BΣ⁰₂ [`WeakBase.min_iff`†]. Both equivalences hold in every model of RCA₀. For orders with one named map there is an analysis by hand, not in Lean; the remaining calculi were not examined.
2. **Use in a proof:** no theorem outside this subject has been proved with one of these calculi.
3. **Moving maps:** they are treated for the order alone, without strength bounds. With sums, a special class of patterns has least copies [`gen_least`†]; whether a program decides which patterns occur, or lists the minimal copies, is open. Work on this question was stopped; nothing is refuted.
4. **The measure itself:** the calculi of section 2 use a club filter that exists anyway. A general theorem for functions from L_δ[V], saying which of them give a calculus and what it sees of V, is open; work on it was stopped, too.
5. **More than one measure:** not begun here.

For section 1 the open points are these: whether κ determines a countable level in which every element is definable, without the hypothesis on Łoś's theorem; two critical points κ < κ′ at a length δ < κ⁺ against a length δ′ ≥ κ′⁺, except when κ′ has a normal measure on all its subsets [`short_to_measure`†]; whether V and V′ agree in a collapse with κ′ = κ that leaves out ordinals below κ; an example in Lean that does not start from a normal measure on all subsets of some ordinal. The literature mostly uses the levels J_α[U]. If ω^δ = δ, then J_δ[U] = L_δ[U] [`levels_agree`†], so uniqueness from κ⁺ and condensation hold for them in the same words [`one_measure_J`†, `condensation_J`†]; right after such a δ the two can differ [`levels_differ`†]. Fine structure is not treated.

Apart from the remark on ideals in section 1, this page makes no statement about consistency strength. It claims no novelty: many of the theorems are known, or follow known methods, and are now checked by machine.
