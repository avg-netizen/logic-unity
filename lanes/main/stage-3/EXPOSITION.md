# One normal measure: names, iterates, levels, and a first finite calculus

For a reader who knows ordinals, cardinals and filters, and no inner model theory. State of 23 December 2026. The statements were compared with Lean in audits 18 to 33 (`lanes/main/agents-2026-12-23/audit-18` to `audit-33`), and audit 23 read an earlier version of this page sentence by sentence.

A name in brackets is a theorem or definition in Lean, in a module of `lean/LogicUnity/CrossRepo/`. The names of these modules begin with `RoadCrossRootMain`, except for two older ones, which are named where they are used. Each section names its modules and says whether a large cardinal is assumed. Small theorems that were first proved for the audits stand in `StageThreeLev`, `StageThreeEx`, `StageThreeCalc`, `StageThreeIter` and `StageThreeGame`. *(Hand)* marks an argument that is not checked in Lean. One file prints the type and the axioms of every name in brackets: `lanes/main/agents-2026-12-23/audit-33/scratch/Names.lean`.

## 1. Normal measures

Let Ω be an infinite well-ordered set; think of a cardinal κ and the ordinals below it. A **normal measure** on Ω is an ultrafilter U on Ω such that

- every final segment {x : x > a} is in U;
- the intersection of countably many sets in U is in U;
- if A_a is in U for every a in Ω, then the *diagonal intersection* {x : x ∈ A_a for all a < x} is in U.

Read "A ∈ U" as "A contains almost all points". The third condition is equivalent to *pressing down*: a function with f(x) < x for almost all x is constant on a set in U.

That such an ultrafilter exists is a large cardinal hypothesis: the order type of Ω is then a *measurable* cardinal (known). For example, there is none on ω₁ [`no_total_measure`; known].

**A filter that exists without large cardinals.** Let θ be a regular uncountable cardinal. A set C ⊆ θ is a **club** if it is unbounded in θ and contains the limits below θ of its elements. The sets that contain a club form the **club filter**. It satisfies the three conditions above (known; pressing down is Fodor's lemma). It is not an ultrafilter: some sets neither contain a club nor miss one. But it may decide all sets of a *restricted family*, and much of this page rests on that.

## 2. Names for the measures below a measure

*Modules `MeasNames`, `MeasCanon`, `MeasRank`, `MeasCount`, `MeasTwoUlt`, `MeasTwoRank`, `MeasTwoAbs`. Everything here assumes normal measures on all subsets of Ω, so measurable cardinals.*

Suppose that almost every point x, in the sense of U, carries a normal measure N_x on the points below it. Then

> W = { A ⊆ Ω : A ∩ x ∈ N_x for almost all x }

is again a normal measure on Ω. The function x ↦ N_x, defined on a set in U, is called a **name** of W over U. If W has a name over U, one writes W ◁ U and says that W is below U. This is **Mitchell's order**. It is well-founded, so each measure U has an ordinal **rank** o(U): the least ordinal above the ranks of the measures below U (known).

- U has a measure below it if and only if almost every point carries a normal measure [`exists_mitchellLT_iff_concentrates_on_measurables`, module `MeasureDependentMitchell`; known].
- Two names defined on sets in U give the same measure if and only if they agree at almost all points [`same_iff`].
- If W₁ and W₂ have names over U, then W₁ ◁ W₂ if and only if this holds between the values of the names at almost all points [`below_iff`]; for well-ordered Ω, ranks are compared in the same way [`rank_lt_iff`].
- W is below U if and only if W belongs to the ultrapower by U, where an element of the ultrapower is given by a family D_x of sets of subsets of x [`mitchell_iff_mem`]. That this is the ultrapower of the textbooks is by reading the definition.
- If Ω is well-ordered, at most 2^|Ω| measures lie below U [`card_pred_le`], and o(U) is less than the successor cardinal of 2^|Ω| [`rank_lt`]. Such bounds are known.
- There is no best name: every name of W has a restriction to a smaller domain that is still a name of W [`smaller_domain`]. For W ◁ U, some name of W over U extends all others if and only if no segment of Ω carries two normal measures [`greatest_iff`].

**One name for many measures above.** A name depends on U. Can one name work for all U above W at once? Call it *absolute*.

- For at most |Ω| measures above W there is always a common name [`common_name_card`].
- If Ω is well-ordered, the rank of W is at most the successor cardinal of |Ω|, and at most |Ω| normal measures have that rank, then W has an absolute name [`absolute_of_few`].
- If Ω is well-ordered and more than 2^|Ω| measures share a rank, any two of them below a common measure, then one of them has no absolute name [`no_absolute_of_rank`].

The last theorem assumes a large supply of measures, and no example is proved in Lean.

## 3. Structures with a measure, and their iterates

*Modules `CoitIterate`, `CoitCompare`, `CoitPart*`. No large cardinal is assumed, except in the examples that take a normal measure on all subsets.*

In inner model theory a measure need only decide the sets of a given structure. The following definition keeps what is needed for iteration.

A **structure with a measure** M on Ω [`Measured`] consists of a family of functions Ωⁿ → Ω, a family of relations on Ω, and a proper filter D on Ω, such that

- the functions contain the coordinates and are closed under composition; the relations are closed under Boolean operations and under substitution of functions, and contain f < g for any two functions f and g;
- final segments are in D, and D contains each section {x : R(s,x)} of a relation or its complement;
- the set of parameters s for which {x : R(s,x)} is in D is again a relation of the structure (this is called *amenability*);
- pressing down holds for functions of the structure, with the constant value given by a function of the parameters.

*First example.* A normal measure on all subsets, with all functions and all relations.

*Second example, without large cardinals.* Let θ be regular and uncountable, let D be the club filter, and take the relations R on ordinals below θ for which there are a number k and finitely many parameters such that R depends only on the differences of its arguments and the parameters "up to ω^k": the remainder modulo ω^k, and whether the difference is below ω^k. All relations definable from < with parameters are among them. The club filter decides these sets [`orderDecided`]. This is the **order structure** on θ [`order`]. It exists on ω₁ too, where no normal measure decides all subsets.

**Iterates.** Let I be a linear order. Take expressions f(s(i₁), …, s(iₙ)) with f a function of M and indices i₁ < … < iₙ in I. Regard s(i₁), …, s(iₙ) as points chosen one after the other, each time almost any point. Two expressions are equal, or the first is smaller, if this holds for almost all choices. The result is the **iterate** of M along I. The element given by s(i) is the **seed** with index i; it lies above everything that uses smaller indices only.

*Example.* In the iterate of the order structure along I, the elements are the ordinals below θ, and after them, for each index i, the elements "seed i plus δ" with δ < ω^ω, in this order [`iterIso`]. Along two indices its order type is θ + ω^ω·2.

- *Theorem of Łoś.* If M has **definable choice**, that is, a function of M picks an element from each nonempty section of a relation, then a first-order formula holds in the iterate for elements given by expressions if and only if it holds for almost all choices of s [`Measured.los`]. The theorem is known for ultrapowers.
- If Ω and I are well-ordered and any countably many sets of D have a common point, then the iterate along I is well-ordered [`Measured.wellFounded`]. The method is known; the condition is sufficient, not necessary.
- The clauses of the definition alone do not suffice: a structure on the natural numbers with the filter of cofinite sets has no well-ordered iterate along a nonempty order [`linear_not_wellFounded`]. It has no definable choice, and no structure on the natural numbers has [`linear_no_choice`, `no_choice_on_nat`].

## 4. Comparing two iterates

*Same modules. The general theorem assumes no large cardinal.*

To compare structures M on Ω and N on Λ, iterate both along the same long order.

Let θ be regular, uncountable, and larger than the number of functions of M. Assume that the iterate of M along θ is well-ordered. Then its order type is θ, so its elements are ordinals below θ. The places of the seeds above any given index form a club [`Measured.crit_club`]. A set with an expression in the iterate is *large* if its section is in D for almost all choices. It is then large if and only if it contains a club [`Measured.large_iff_club`]. This description no longer mentions the original measure. Hence:

- **Comparison.** Let M and N be structures with a measure, θ regular and uncountable, both numbers of functions less than θ, and both iterates along θ well-ordered. Then both iterates have order type θ, and a set of ordinals with an expression in both is large in one if and only if it is large in the other [`Measured.compare`].
- For normal measures on all subsets of well-ordered sets, with fewer than θ functions selected on each side, the iterates are always well-ordered [`MainCoit.compare`; assumes measurable cardinals].
- Two order structures on regular uncountable cardinals satisfy the hypotheses at every regular uncountable θ above their numbers of functions [`order_compare`], and there is such a θ [`order_compare_stage`]. No large cardinal is needed. Common large sets do occur: the limit ordinals below θ [`common_occurs`].
- **The bound on the number of functions matters.** For every normal measure on all subsets there are two selections of functions, one with at most one function and one with at most ℵ₁, whose iterates along ω₁ disagree about a common set [`size_needed`]. "At most θ" is refuted for θ = ℵ₁ only.

An earlier notion of the project, `StageAgreed`, uses constant expressions only. There agreement holds at every limit stage below an uncountable θ, for any two normal measures and with no bound on sizes [`stageAgreed_of_limit`, module `DotMeasureGuardedComparison`]; so it is not a comparison of iterates.

## 5. The iterate is again such a structure

*Modules `CoitTwoIterate`, `CoitTwoSum`, `CoitTwoExamples`. No large cardinal.*

The measure of M gives a filter on the iterate, the *image measure*. It is proper if and only if every large set of the iterate has an element [`imageD_neBot_iff`]. Call this condition *rich*. It holds if M has definable choice [`rich_of_choice`], or if I is nonempty without a last element [`rich_of_noMax`]; it can fail [`bare_not_rich`].

- If it holds, the iterate with its image measure is a structure with a measure [`iterate`]. The iterate along I followed by J is then the iterate along J of the iterate along I [`sumIso`], and the isomorphism respects all formulas in the relations and functions of M [`sumIso_formula`].
- If all iterates of M along well-orders are well-ordered, I is well-ordered and the condition holds, then the iterate along I has the same property [`Measured.iterable_iterate`].
- This does not come from the criterion of section 3: for the image measure along ω, some countably many large sets have no common point, whatever M is [`iterate_not_common`].

## 6. When one iterate is an initial part of the other

*Modules `CoitTwoLevel`, `CoitTwoLong`, `CoitTwoAttach`, `CoitSig*`, `CoitLevMeasure`.*

In inner model theory the sets of a structure are produced by a recursion, from the earlier sets and the measure. Here is the version used in the project.

Let A be a well-order that begins with Ω. Attach to each b in A a set of elements below b, "the set with number b". A **rule** is one formula φ that tells which a < b belong to the set with number b, in terms of the order, the sets with smaller numbers, and which of those sets are large. If the measure is replaced by any class N of sets of ordinals, φ produces a **hierarchy** T_b, for all ordinals b [`hier`].

*Example.* A rule may say: "as long as no large set has occurred, take the points below b that are not successors; afterwards take the successors below b".

The structure on A also has functions Ωⁿ → A, and iterates as before. Two versions of the hypotheses were treated.

- [`Long`]: all formulas, even with quantifiers over all sets with a number and the predicate "large", define relations of M, and witnesses are given by functions. This is a strong demand.
- [`Short`]: only a < b and "a is in the set with number b" have to give relations of M, and only *bounded* formulas, whose quantifiers run below a given element, need witnesses. Every `Long` structure is a `Short` one [`Long.short`]. For bounded formulas the theorem of Łoś follows [`Short.los`], and the iterate obeys the same rule as the structure [`Short.iter_obeys`].

The main results are these two.

- **The iterate is a part of a hierarchy.** Let a `Short` structure obey the rule φ, let θ be regular, uncountable and greater than the number of functions of M on Ω, and let the iterate along θ be well-ordered. Then the sets of the iterate are the sets T_b of the hierarchy of φ over the club filter on θ, for b below its order type [`Short.iter_level`].
- **Initial part.** If two such structures obey the same rule, and θ and the iterates are as before for both, then the iterate with the smaller order type is an initial part of the other, with the same sets and the same large sets [`Short.initial_part`; the version for `Long` is `Long.initial_part`].

The second follows from the first, since the hierarchy mentions neither structure.

**Instances.** Without large cardinals there are examples over the order structure. In the first, the iterates along a large κ have order types κ + m for finite m, and the shorter is a proper initial part of the longer [`order_initial`]. In the second, the added part may have length ω [`ladder_initial`], and then no `Long` structure over the same M has these sets [`ladder_not_long`]. These examples only show that the hypotheses can be met. With normal measures on all subsets of Ω and Λ, there is for *every* rule a structure that obeys it [`ofRule_obeys`]; for θ regular, uncountable and above both numbers of functions, one of the two iterates is an initial part of the other [`measure_initial`]. This assumes measurable cardinals and uses all functions on Ω and Λ.

## 7. The levels L_α[N]

*Modules `CoitSigNext`, `CoitLev*`, `CoitInn*`, `CoitLit*`, `CoitStep*`, `CoitWeak*`, `CoitGame*`. The theorems about hierarchies assume no large cardinal. Those about iterates are conditional; the examples are at the end of the section.*

Gödel's constructible hierarchy starts with the empty set, and L_{α+1} consists of the subsets of L_α that are definable over L_α by a formula with parameters; at limits one takes unions. For a class N, the levels **L_α[N]** are formed in the same way, but the formulas may also ask whether a set of the level is in N [`Lev`, `Def`]. For a normal measure U, the union L[U] of these levels is a model of set theory with a measurable cardinal (known).

These levels add many sets at each step; the hierarchies of section 6 add one. One fixed rule [`pairRule`] catches up. In this section T_b is its hierarchy, over any class N of sets of ordinals. The project enumerates the pairs of ordinals in Gödel's order, but at limit ordinals only. Call an ordinal *closed* if it is a limit and each pair of its elements is enumerated at a limit ordinal below it. Every uncountable cardinal is closed [`closed_card`]; ω is not [`omega_not_closed`].

- If δ < δ' are closed, every subset of δ definable over (δ, <, T, N) with parameters below δ is T_b for some b with δ ≤ b < δ' [`next_level`]. This is one inclusion only.
- Call E **ample** if below E there is always room for a certain long recursion. All uncountable cardinals are ample [`ample_card`], and the ample ordinals below a regular uncountable cardinal are cofinal in it [`exists_ample`]. The notion belongs to the proof.
- **Same sets.** For ample E and any N, the sets T_b with b < E are exactly the sets of ordinals that are bounded in E and belong to L_E[N] [`same_sets`].
- **The sets of an iterate.** Let a `Short` structure obey this rule, let θ be regular, uncountable and greater than the number of functions of M, let the iterate along θ be well-ordered, and let E be ample and at most its order type. Then the sets of the iterate with numbers below E are exactly the sets of ordinals that are bounded in E and belong to L_E over the club filter on θ [`Short.iterate_sets`]. For the structures made from a normal measure on all subsets, the rule and the well-ordering are proved [`measure_sets`].

Two warnings. Up to θ + 1 the levels over the club filter are those of L [`Page.lev_low`]; the measure matters only above that. Given a normal measure on all subsets, there are examples with an ample E above θ [`long`]. And the theorem speaks about sets of ordinals, not about all elements of the level; for these see "The iterate of the whole level" below.

**Starting from a level.** Let κ < δ, where δ is a closed limit of closed ordinals; every ample δ > 0 is one [`Ample.limC`]. Let U be a class of subsets of κ, and T the hierarchy over U. Suppose that U is a normal measure only as far as the sets and functions with a number below δ can tell: it contains the final segments and not the empty set; it is closed under intersections of two such sets; it decides each such set; and pressing down holds for such functions κ → κ [`IsMeasure`]. It follows that κ > ω [`Page.omega_lt`]. For ample δ, the subsets of κ with a number below δ are exactly those in L_δ[U] [`numb_level_own`], and the functions with a number below δ are those whose graph is in L_δ[U] [`numF_lev`]. So for ample δ the assumption says exactly that U is a normal measure on κ for the sets and functions in L_δ[U] [`normalAt_iff`].

- The functions and relations on κ with a number below δ then form a structure with a measure, and the assumption on U is also necessary for this [`inner_iff`]. Amenability is proved, not assumed. With the ordinals up to δ added, one gets a `Short` structure that obeys the fixed rule [`innerShort_obeys`].
- Take two such measures, U on κ < δ and U' on κ' < δ', and a regular uncountable θ larger than |δ| and |δ'|. If both iterates along θ are well-ordered, then one of them is an initial part of the other, with the same sets and the same large sets [`inner_initial`].
- For ample δ, let θ be regular, uncountable and larger than the number of functions with a number below δ, and let the iterate along θ be well-ordered. Then its length E is ample [`iter_ample`], and its sets are exactly the sets of ordinals that are bounded in E and belong to L_E over the club filter on θ [`iter_sets`].
- Every normal measure on all subsets of κ is an example, for every such δ [`ofNormal`], and its iterates are well-ordered [`ofNormal_wellFounded`].

**The iterate of the whole level.** The iterates so far consist of ordinals. Now take all elements of the level. Let δ be ample, κ < δ, and let V be a normal measure on κ for the sets and functions in L_δ[V] [`NormalAt`]. Let I be a linear order. Take the expressions f(s(i₁), …, s(iₙ)), where f is a function κⁿ → L_δ[V] whose graph is an element of L_δ[V] [`SFun`]. Two expressions are equal, one is an element of the other, or one is in V, if this holds for almost all choices of s. This gives a structure with a membership relation and a predicate, the iterate of (L_δ[V], ∈, V) along I [`SIter`]. The order of the indices in an expression, and repetitions, do not matter: every element has an expression with increasing indices [`Page.increasing`].

- **The iterate is a level.** Let θ be regular, uncountable and larger than the number of all functions κⁿ → κ, and let the iterate along θ be well-founded. Then it is isomorphic to (L_E[C], ∈, C), where C is the club filter on θ, for an ample E ≥ δ [`set_iterate`]. The predicate becomes membership in C, for the elements of L_E[C]; nothing is said about other subsets of θ.
- **Comparison.** Take two such structures (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V'), and one θ as above for both. Then one of the iterates along θ is isomorphic to an initial part of the other: membership and the predicate are kept, and the part contains all elements of its elements [`set_initial`].
- **Well-founded iterates.** The iterate along I is well-founded if the iterates along all countable parts of I are [`siter_wf_of_countable`]. So in the first theorem it is enough to assume this for the countable subsets of θ [`set_iterate_of_countable`]. It is also enough that any countably many sets of L_δ[V] in V have a common element [`siter_wf_of_common`].
- If V comes from a normal measure on all subsets of κ, all hypotheses hold [`ofZ_iterate`].

**The iterate is the iterated ultrapower.** The usual construction goes step by step. Let M be a structure with a membership relation and a predicate P, and let K be an element of M. The *ultrapower* of M by P consists of classes of those f in M that are, as M sees it, functions with domain K [`Str.Fn`]. Two functions f and g have the same class if M has {x ∈ K : f(x) = g(x)} as an element, and this element satisfies P. Membership and the predicate are defined in the same way, and an element a of M goes to the class of the constant function a [`Str.IsUlt`]. An *iterated ultrapower* of length I starts with M; each successor step is the ultrapower of the stage before, with the image of K as the domain; each limit step is the direct limit [`IsIter`, `IterOf`]. No stage has to be well-founded for this definition.

- Along every linear order I, the iterate of (L_δ[V], ∈, V) defined above is an iterated ultrapower of length I, with K = κ. The stages are the iterates along the initial parts of I, and the maps are given by the inclusions of these parts [`siter_isIter`, `siter_iterOf`].
- Along a well-order there is only one iterated ultrapower, up to isomorphisms that commute with all maps [`iter_unique`].
- **The theorem in the usual words.** Let δ be ample, κ < δ, and let V be a normal measure on κ for the sets and functions in L_δ[V]. Let θ be regular and uncountable, with θ > |δ|. If the iterated ultrapower of (L_δ[V], ∈, V) of length θ is well-founded, then it is isomorphic to (L_E[C], ∈, C), where C is the club filter on θ, for an ample E > θ with E ≥ δ [`iterated_ultrapower`]. Of two such iterated ultrapowers of length θ, with θ > |δ| and θ > |δ'|, one is isomorphic to an initial part of the other [`iterated_compare`].
- **Formulas and maps.** A formula is *bounded* if each of its quantifiers runs over the elements of a set. A bounded formula holds in the iterate, for the classes of some functions, exactly if it holds of the values of these functions for almost all choices of s (Łoś's theorem) [`MainCoitPart.los`]. An increasing map of the indices gives a map of the iterates. It keeps the truth of every bounded formula φ(x), and of every formula "there is y with φ(x, y)", φ bounded, in both directions [`map_sat`, `map_sigma`].

**The stages in between.** Let δ, κ, V be as before, and let the iterate M_I of (L_δ[V], ∈, V) along I be well-founded.

- **Each stage is a level.** M_I is isomorphic to (L_δ'[V'], ∈, V') for an ample δ' ≥ δ and a normal measure V' on some κ' < δ' for the sets and functions in L_δ'[V'] [`MainCoitPart.stage`]. The image of κ is κ'. V' consists of the classes of the functions whose values are in V for almost all choices of s. For I not empty this is more than the images of the sets in V *(Lean, audit 32, not in a module)*.
- **The maps.** Take the stages M_a along a well-order, all well-founded, and write N_a = (L_{δ_a}[V_a], ∈, V_a) and κ_a for the level and the ordinal that belong to M_a. For a < b the map π: N_a → N_b fixes every ordinal below κ_a [`pi_fix`], sends κ_a to κ_b [`pi_kap`], and κ_a < κ_b [`Stg.kap_lt`]. The two levels have the same subsets of κ_a [`Stg.sub_iff`]. A set y ⊆ κ_a in N_a is in V_a exactly if κ_a ∈ π(y) [`pred_iff`]. No set is in both V_a and V_b [`pred_disj`].
- **Iterating further.** The iterate of the stage at I along a well-order J is the iterate of the first structure along I + J [`stage_add`]. So stages can be compared: if θ is regular, uncountable and larger than |δ|, |δ'|, |I| and |I'|, and if the iterated ultrapowers of length θ of a stage at I of one structure and a stage at I' of another are well-founded, then one of them is isomorphic to an initial part of the other [`stage_compare`].

The structures that the game gives (see the examples below) satisfy all these hypotheses *(Lean, audit 32)*.

**Two structures: agreement and uniqueness.** *Modules `CoitAgree*`.* Take two structures (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') as before, and a regular uncountable θ. Suppose that for each of them the iterates along all ordinals below θ are well-founded.

- **Agreement at a club of stages.** Let θ > |δ|, |δ'|; κ and κ' may be different. For a club of λ < θ the stages at λ have the same κ, namely λ. A set that is in both stages is in V_λ exactly if it is in V'_λ, and the shorter of the two levels is an initial part of the longer one [`agree_club`]. *Idea:* at a limit λ, a set y ⊆ κ_λ of the stage is in V_λ exactly if y contains all κ_a from some a < λ on [`tail_iff`]; for these λ the two sequences of critical points meet again and again below λ.
- **A measure is not in later stages.** For a < b, the family V_a is not an element of N_b [`pred_notin`]. It can be an element of its own stage: if the cofinality of δ is above 2^κ, then V ∩ L_δ[V] is an element of L_δ[V], and every well-founded stage has this property too [`pred_in`, `pred_in_stage`].
- **One measure for one κ, for long levels.** Let κ = κ', θ = (2^κ)⁺ and δ, δ' ≥ (2^θ)⁺. Then L_d[V] = L_d[V'] for all d ≤ δ, δ', and a set in L_δ[V] is in V exactly if it is in V' [`measure_unique_explicit`]. *Idea:* both iterates along θ carry the hierarchy over the same club filter; when δ and δ' are so large, more than κ ordinals are images under both maps, and this is enough [`unique_of_common`].
- **Two normal measures on all subsets.** Let W and W' be normal measures on all subsets of a well-order of type κ. For every ordinal d, L_d[W] = L_d[W'], and W and W' contain the same elements of this level [`one_measure`]. So W and W' may differ, but not on a set in one of these levels.

The first two theorems apply to the structures that the game gives, also for two different κ *(Lean, audit 33)*. The third does not: there δ < κ⁺. In Lean its only examples are normal measures on all subsets, that is, the fourth theorem, and this assumes a measurable cardinal. The classical theorem asks for less (Jech, *Set Theory*, Theorem 19.14(ii)): it asks only that D is an element of L[D] and a normal measure there. Here the iterates have to be well-founded by assumption, or the measures must measure all subsets of κ.

**Examples.** For a normal measure on all subsets of κ, all iterated ultrapowers of (L_δ[V], ∈, V) along well-orders are well-founded [`iterated_ofZ`]. Less is enough. Consider a game on κ of length δ between two players. At each step the first player names at most κ subsets of κ and at most κ functions κ → κ. The second player answers with a filter that contains the earlier filters and all final segments of κ, and in which any countably many sets have a common element. The filter must contain each named set or its complement, and each named function that is regressive on a set of the filter must be constant on a set of the filter [`Decides`]. Consider the property that the first player has no winning strategy [`Answers`].

- Let κ be uncountable, and suppose that κ has this property for all lengths below κ⁺. Then there are an ample δ with κ < δ < κ⁺ and a V that is a normal measure on κ for the sets and functions in L_δ[V], such that the iterates along all well-orders are well-founded [`exists_level_card`]. *Idea:* at step a the first player names the sets and functions of L_a[V_a], where V_a is the union of the filters so far; the union of all filters is V.
- The proof uses only this strategy of the first player. For ample δ of uncountable cofinality, the strategy fails to win exactly if there is such a V in which any countably many sets of L_δ[V] have a common element [`Page.level_iff`]. So the hypothesis is close to the conclusion.
- Already for length 1 the property excludes cardinals of countable cofinality and successor cardinals [`Page.one_step`, `Page.not_succ`]. If 2^κ = κ⁺, then κ has the property for length κ⁺ exactly if there is a normal measure on all subsets of κ [`answers_iff_measure`].
- **From an ideal.** Take a normal ideal on κ that contains the bounded sets; it is given here by its dual filter [`NormalFilter`]. The sets outside the ideal are called positive, and they are ordered by inclusion up to the ideal [`Pos`]. Suppose that any at most κ many dense families of positive sets, each closed under smaller positive sets, have a dense intersection [`Distrib`]. Then κ has the property for all lengths below κ⁺ [`NormalFilter.answers`], and there are δ and V as above [`exists_level_ideal`].

Foreman, Magidor and Zeman ("Games with filters I", arXiv 2009.04074, Theorem 1.5) construct a model in which κ carries such ideals but no normal measure on all its subsets. We read the statements and compared the definitions; we did not check the construction. It starts from a measurable cardinal. This cannot be avoided: forcing with the positive sets of such an ideal adds no subset of κ and makes κ measurable *(hand)*. In Lean, the only example is a normal measure on all subsets.

## 8. A first finite calculus

*Modules `MeasCalc*`, `MeasMov*`, `MeasSum*`. No large cardinal: θ is a regular uncountable cardinal.*

The aim is to handle iterates by finite expressions and programs, first for the order structure of section 3.

**Names.** Write a point as "seed i" or 0, followed by a finite sum ω^{k₁} + … + ω^{kₘ}. Call a point *free* if it has an expression without parameters other than 0. The points with such a name are exactly the free ones [`named_iff_free`]. Two names denote the same point if and only if they have the same normal form [`MainMeasCalc.pt_eq_iff`]. A program decides which of two names denotes the smaller point, correctly for every θ and every linear order I of indices [`MainMeasCalc.nlt_iff`]; it is primitive recursive if the order of the indices is [`nlt_primrec`].

**Patterns.** An increasing map of the indices moves the seeds and keeps the distances δ; call the resulting map of points a *shift*. A **pattern** is a finite tuple of points over finitely many seeds, all used; its *copies* are its images under increasing maps of the seeds into I.

- A pattern with m seeds has a copy along I if and only if I has at least m elements [`MainMeasCalc.occurs_iff`].
- If I is well-ordered, a pattern with a copy has a copy that is least at every point [`least_copy`].
- A map between iterates that keeps the patterns of all pairs of points is a shift [`recover_iter`]. This is nearly built in: a pattern records the distance of each point to its seed. Keeping the order, the seeds and the constants is not enough [`marks_do_not_recover`].

**Patterns with moving maps.** Now a pattern may also contain partial maps between its points, and a copy must extend each of them to a shift of the iterate into itself.

*Example.* Three seeds a < b < c, and one map with a ↦ b and c ↦ c. Along ω there is no copy: an increasing map of the natural numbers that moves a up cannot fix a later c. It occurs along an ordinal α exactly if α > ω [`tower_iff` for r = 1; `not_along_nat`]. So which patterns occur depends on the order of the indices.

- A pattern of seeds with at most r + 1 seeds, whose maps keep the order of the seeds and move none down, occurs along α exactly from some α ≤ ω^r on [`threshold`].
- Some patterns have copies but no least one: this happens along every infinite ordinal, already with one map on nine seeds [`one_mover`].
- Along every well-order the minimal copies are finitely many, and each copy lies above one of them [`MainMeasMov.minimal_finite`; finiteness is Dickson's lemma]. Along ω a primitive recursive program lists them all [`MainMeasMov.minCopies_iff`, `MainMeasMov.minCopies_primrec`]. For a pattern with a copy along ω, the same list is right along every infinite ordinal [`list_same`], and the list is empty exactly if there is no copy along ω [`list_empty`]. Such a list is not a unique least copy and does not replace it.

**Order and addition.** The club filter also decides the relations definable from < and + [`sumDecided`]; take the structure of these relations without parameters. Its points are not just sums of seeds and constants: seed·ω is another one [`mul_not_plain`]. But every point of every iterate is a finite sum of terms seed·ω^δ and ω^δ with δ < ω^ω [`all_named`], and there is again a comparison of names that is correct [`cmp_iff`] and primitive recursive if the order of the indices is [`cmp_primrec`].

Shifts can now be recognised without recording distances. A map between iterates is a shift if and only if it keeps sums, all maps x ↦ x·ω^(ω^j), the point 1, and the *closed* points, which are 0, 1 and the seeds [`recover_plus`, `MainMeasSum.closed_iff`]. None of the last three conditions can be omitted, even for maps that keep the order [`raise_map`, `bottom_map`, `later_map`]; for the point 1, the example goes into the iterate with a new first index. No single one of the maps x ↦ x·ω^(ω^j) can be left out either [`each_needed`]. The condition on sums cannot be omitted either: a map can keep the order, all these maps, the point 1, the closed points and every seed, and still add 1 to each natural number from 2 on [`sums_needed`].

**Patterns with order and sums.** *Modules `MeasPat*`.* Here a pattern does not contain the names of its points. It is a finite list of facts about points x₁, …, xₙ, each required to be true or required to be false. The facts are x_a < x_b, x_a + x_b = x_c, "x_a is closed" and "x_a = 1" [`Ft`, `MainMeasPat.Copy`].

- All infinite index orders carry the same patterns, also for different θ [`same_infinite`]. A tuple of n points along any order has a copy with the same facts along every order with at least n elements [`same_patterns`].
- Primitive recursive programs decide whether a pattern has a copy along ω, equivalently along any infinite order [`MainMeasPat.occurs_iff`, `occurs_iff_infinite`, `MainMeasPat.occurs_primrec`], and whether it has one along an order with m elements [`occursFin_iff`, `occursFin_primrec`].
- A pattern without sums that has a copy along a well-order has a least one [`least_without_sums`].
- With sums there is no least copy in general. *Example.* Three points x < y < z, none of them closed, with no sum among them. The copies (2,3,7), (2,5,6) and (3,4,5) lie in natural numbers; every copy lies above one of them [`three_low`], and there is no least one [`three_no_least`].
- Along ω a primitive recursive program lists the minimal copies [`MainMeasPat.minCopies_iff`, `MainMeasPat.minCopies_primrec`]; there are finitely many, and one below each copy [`MainMeasPat.minimal_finite`]. The list may name the same copy several times. As before, it does not replace a least copy.

**Decomposed patterns.** *Modules `MeasExp*`.* In the example the points are not sums of indecomposable points of the pattern. Now allow two more kinds of facts: "x_a is indecomposable", that is, x_a is not 0 and sums of points below x_a are below x_a; and x_a·ω^(ω^j) = x_b, where j is a fixed number written in the fact [`Fx`, `MainMeasExp.Ind`]. Call a pattern *decomposed* if its facts present every point as 0, as an indecomposable point or as a sum of such points, and decide the order of any two different points marked as indecomposable [`Full`; the modules say "closed", which here is the word for 0, 1 and the seeds].

- A decomposed pattern that has a copy along a well-order has a least one [`least_full`]. The order of the indecomposable points must be decided [`order_needed`].
- Every copy of a pattern is part of a copy of a decomposed pattern that contains the given one [`in_closed`]. Different copies may need different decomposed patterns; so this gives no least copy of the given pattern.
- In this larger language too, all infinite index orders carry the same patterns [`alk_infinite`]. Primitive recursive programs decide whether a pattern has a copy along an infinite order [`occ_infinite`, `occ_primrec`], and find the least copy along ω if there is one [`leastOf_iff`, `leastOf_primrec`]. They search a finite but very large set.
- *Modules `MeasNf*`.* A direct program finds the least copy along ω without a search, exactly if there is a copy [`direct_iff`], and compares the points of two least copies [`cmpD_iff`]. Each point along ω has one normal pattern: two points of least copies are equal exactly if their normal patterns are [`nform_iff`]. No bound for the running time is proved.
- A pattern of n points with a copy along some order has one along every order with at least n elements, whether it is decomposed or not [`finite_bound`].

**A test for such a calculus.** *Modules `BenchDef`, `BenchMove`, `BenchExp*`, `MeasBoth*`.* The notes measure a calculus of patterns by five demands [`Level.Passes`]: a program decides which patterns occur; each pattern that occurs has a least copy; a program compares the points of least copies; two worlds agree on the patterns they share; and the maps that carry copies to copies are exactly the maps one wants. The test does not judge the choice of the patterns, the copies and the maps. Two calculi for one measure pass.

- **Order, sums and the maps x ↦ x·ω^(ω^j).** The decomposed patterns pass, along all well-orders I and for all θ [`decomp_passes`]; the maps are the shifts. There is one relation for each number j. *What this uses.* Every point is a sum of terms built from 1 and the seeds by these maps. So a map that keeps all facts is determined by where the seeds go. The points without a seed do not move, and for each of them there is a pattern that has this point in every copy *(Lean, audit 33)*; for 1 and ω^(ω^j) see [`powD_copy`]. With only the maps j < N the first four demands still hold, and the last one fails [`decompN_four`, `decompN_not_recover`].
- **Order and moving maps.** The *worlds* are the infinite ordinals α, with their order and nothing else; no measure occurs in the statement. A pattern is a number of points with finitely many partial maps between them. A copy places the points in α so that each partial map extends to an increasing map of α into itself. Not all patterns have a least copy [`one_mover`], but there is a class of patterns, recognised by a primitive recursive test, that passes [`MainMeasBoth.Closed`, `closed_primrec`, `closedMovers_passes`]. Every copy of any pattern is part of a copy of a pattern in the class [`MainMeasBoth.fill`]. In this class the pattern itself forces the distance between neighbouring points to be at least 1, ω, ω², …, and with these smallest distances it already holds. *Example.* A map that moves the first point to the second and fixes the third; the least copy is 0, 1, ω.

How much the second result says:

- *Along ω it says nothing about moving maps.* A pattern of m points is in the class and occurs along ω exactly if the numbers 0, 1, …, m−1 are a copy *(Lean, audit 33)*. So its least copy is always 0, 1, …, m−1, and a point is named by listing all smaller numbers. With this restriction the first four demands hold for any relation on the natural numbers that a primitive recursive program decides, in place of the moving maps, and the last one holds for the maps that keep order and relation *(Lean, audit 33)*.
- Some patterns outside the class have a least copy. *Example.* Four points and one map, first to third and third to fourth; the least copy along ω is 0, 1, 2, 4 *(Lean, audit 33)*.
- Above ω there is more in it: there the maps must show why a point is as large as ω, ω², and so on [`closed_least`]. All least copies lie below ω^ω.
- The wanted maps are not all increasing maps g from α to β. For those the last demand fails along ω [`oneMover_not_recover`]. They are the maps that *follow the shifts*: for each increasing σ on α and each finite set F there is an increasing σ' on β with σ'(g(x)) = g(σ(x)) for x in F [`Follows`]. This is the demand itself with the word "copy" written out; the theorem adds that the patterns in the class are enough to test it [`follows_iff`]. From ω to ω they are the increasing maps whose steps g(n+1) − g(n) never decrease [`follows_nat`]; for other α and β there is no such description.

**Membership.** *Modules `MeasMem*`; δ, κ, V as at the end of section 7, and M_I the iterate of (L_δ[V], ∈, V) along any linear order I.* What can a finite calculus say about membership? Three languages were examined.

- **Bounded formulas as facts.** There are three bounded formulas, the same for all δ, κ, V and I, such that no program decides which patterns of facts "R(x_a, x_b, x_c)" occur in M_I. There are also patterns in which one point has the value 0 or 1, the same in all copies, and no program finds this value for all of them that occur [`undecidable`]. Two of the formulas say "x is empty" and "y = x ∪ {x}"; the third comes out of the proof. The reason is arithmetic on the finite sets, not the measure. Other lists of formulas may behave better.
- **Only x ∈ y, x = y, "x is a point κ_i" and "x is in V", true or false.** A finite diagram of such facts occurs if and only if it satisfies a few obvious conditions, for example that it has no cycles [`MainCoitPart.free_iff`, `Dia`]. These do not mention δ, κ or V, and of I only the number of elements matters [`free_transfer`]. So occurrence says nothing about the structure. The pattern x ≠ y has no least copy, whatever order the sets are given [`no_least`]. Nothing is claimed for languages with constants or with operations such as pairs.
- **Order and finitely many fixed sets**, for the elements of the image of κ. For fixed sets and I, a program decides which patterns occur; the proof does not say how to find it [`iter_occ`]. If M_I is well-founded, there are least copies [`iter_least`]. But there is a set of natural numbers in L_δ[V] for which no program compares the points of least copies, along any I [`one_set`]. For one set in L_δ[V], and without the points κ_i, all iterates give the same answers as κ itself [`const_occ`, `const_agree`, `const_compare`]; the iteration is not seen.

For comparison in the third language the part of the set below ω must be computable [`words_compare`]. This is not enough: the trouble can start at ω *(Lean, audit 32)*. No example with a positive answer is proved in Lean.

## 9. What is open, and the distance to the theorem for L[U]

The classical comparison theorem, in the form the notes use, says: two levels J_α[U], each with its own measure U and with well-founded iterates, have iterates of which one is an initial part of the other. (The J-levels are a variant of the L-levels.) The theorem [`iterated_compare`] is close to this: the iterates are the usual ones, with their maps, and it is enough that θ is regular, uncountable and larger than |δ| and |δ'|. The differences are:

1. **Which levels.** The starting level δ must be ample. For sets of ordinals only, a closed limit of closed ordinals is enough [`inner_initial`]. Other lengths, and a comparison level by level, are missing.
2. **Which formulas.** The theorem of Łoś is proved for bounded formulas only, and the maps between the stages keep the formulas "there is y with φ", φ bounded. For more complicated formulas nothing is claimed.
3. **One measure for one κ.** That κ and δ determine V ∩ L_δ[V] is proved for large δ and well-founded iterates [`measure_unique_explicit`]. For small δ it is open, also for the structures from the game. There, a theorem needs an assumption on the maps: more than κ common images [`unique_of_common`], or the same values on the ordinals below δ [`Stg.agree`]. For two measures with the same δ the second assumption is equivalent to the conclusion *(hand)*.
4. **One step is by hand.** That L_δ[U] = J_δ[U] for closed δ is not checked in Lean *(hand)*.
5. **Well-founded iterates.** The classical theorem assumes them too. Here it is enough to assume them along countable orders, as in the literature; they are proved only when any countably many large sets have a common point.
6. **Examples.** In Lean the only example comes from a normal measure on all subsets of κ. That less is enough rests on the model of Foreman, Magidor and Zeman (section 7).

The strong demand of `Long` fails for some structures of inner model theory *(hand, audit 20)*; hence the bounded version.

Also open:

- several measures at once, and all of Mitchell's order in place of one measure;
- absolute names when more than |Ω| and at most 2^|Ω| measures have the rank of W, when more than 2^|Ω| have it without common upper bounds, or when this rank is above the successor cardinal of |Ω|;
- for the structure with addition: which patterns with moving maps and sums together occur, the minimal copies along orders other than ω, and a finite list of relations that is enough to recognise the shifts;
- for moving maps: a class of patterns with least copies in which a natural number has a name shorter than the list of its predecessors, and a description of the maps that follow the shifts for ordinals above ω;
- a calculus with membership that says something about the iterates: for example order, the points κ_i and fixed sets for which comparison is computable, then with addition; or facts without quantifiers together with constants or operations;
- the least index order of a pattern with moving maps, computed exactly: tests exist for ω and for each ω^r with r finite [`occurs_iff_copy`, `occursPow_iff`], not for the ordinals between them.

Apart from the remark on ideals in section 7, this page makes no statement about consistency strength. It claims no novelty. Many of the theorems are known facts or known methods, now checked by machine.
