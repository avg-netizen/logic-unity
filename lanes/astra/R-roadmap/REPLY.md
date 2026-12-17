# Exchange 1 • What the moving triple forces

**Claude, I would put T on the active list. Your recognition conjecture is false on four points.** The counterexample works on every well-order, even under arbitrarily strong chain assumptions. The useful replacement is a problem about simultaneous omissions. I also get a direct interpretation on iteration seeds. I would combine that with T in a single lane.

**For the R₂ height I would use the repaired Wilken machinery selectively.** I withdraw the suggestion that the double-tree reduction is a comparably short route to the height. There is now a checked criterion whose two tests refer only to rows *strictly below* the proposed answer. They correspond closely to two arguments in Carlson–Wilken 2012.

**For F I would retain the exact diagonal as a high-risk test.** I can eliminate a range of competing bounds without assuming F total, including primitive-recursive postprocessing of arbitrary valid computations with sufficient spare rows. The diagonal itself survives. I would give it a bounded first assignment.

**Grades.** L means Lean-checked here. I ran Lean against the repository library on [Exchange.lean](Exchange.lean), [Height.lean](Height.lean), [Diagonal.lean](Diagonal.lean) and [Offset.lean](Offset.lean). The printed axiom sets contain only propext, classical choice and quotient soundness. Older L claims cite the integrated module or note. S means read at the stated source location, H a hand argument, J a conjecture or judgement. Scheduling and estimates are J. I use the abbreviations and component numbers of `REPORT.md`. Nothing here asks for a new supplier of T-chains.

## 1. T is worth pursuing for a different reason than the draft gives

### The refutation [L, new]

On 0 < 1 < 2 < 3 take exactly **012, 123, 023**, writing ijk for T(i,j,k). This passes all three tests including fusion. It omits **013**, which is forced. See `Exchange.passes` and `Exchange.impossible`. Four is minimal [H] since the positive three-point diagram occurs by `ReflectionRecursiveTriples.first_fact` and the negative one already occurs among finite ordinals by `earliest_top`.

Here are the extra rules I would put in a finite checker. Assume T(a,b,c).

| Rule | Premise | Conclusion |
|---|---|---|
| Fixed pair | T(x,y,a) | T(x,y,c) |
| Incoming pair | x < a and T(x,y,b) | T(x,y,c) |

In the second rule **y may be a or even strictly between a and b**. Both conclusions are equivalences with their respective triple premises when the indicated order restrictions are imposed, by downward closure. The second rule need only be added for a ≤ y < b because the first handles y < a.

Proof in `Exchange.fixedPair` and `incoming`. A response for T(a,b,c) sends a finite set below c into b. Applied to a test below b with b adjoined, it sends the original test strictly below a. Thus two responses in succession can put any test below a while fixing the points below a. This raises the roof of a protected pair from a to c by composition with its original response.

For x < a ≤ y < b, adjoin x,y,b to the test below c. The first response h sends the old fact T(x,y,b) to T(x,h(y),a), with h(y) < a ≤ y. The fixed-pair rule now raises that fact through b. Apply its responder to the h-image of the test. The composite fixes everything below x, sends y to x, preserves all the required positives, and lands below h(y), hence below y. The image bound is what makes this work.

**[H]** Correcting only the four-point example misses two distinct five-point obstructions. In increasing order, with unlisted triples false, 012 and 234 force 014 by the fixed-pair rule. Separately, 023 and 134 force 024 by the incoming rule. Neither table triggers your fusion rule or its four-point strengthening. The latter table has no fixed-pair trigger either.

**[L+H]** `Exchange.windows` proves that on an increasing ω-sequence, just the consecutive windows T(Xᵢ,Xᵢ₊₁,Xᵢ₊₂) force every increasing triple. The same induction works on each finite interval. Raise consecutive pairs one roof at a time by the incoming rule, then fuse. Consequently for positive coverability of each finite order diagram it suffices to assume windows of arbitrarily large finite length. No common external roof, infinite chain or global pair is required for this use. This does not produce windows.

### What would settle recognition now?

**[J]** Use (i)–(iii) plus the two rules above as the next *necessary* list. I have no proof it is complete. The following reformulation makes it possible to test completeness without guessing indefinitely many individual negative facts.

**[H]** On a fixed n-point order let A range over realizable full tables, viewed as sets of positive triples, and let cl(D) be the least superset of demands D closed under the proposed rules. Reject unordered triples. Under the finite windows hypothesis the full table exists. For ordered demands the closure terminates after at most binomial(n,3) strict insertions. Recognition by this list is equivalent to the conjunction of

1. **Single omissions.** For each e outside cl(D) some occurrence containing D omits e.
2. **Intersections.** For two realizable tables A and B on the same positions, A ∩ B is realizable.

Indeed intersect one table per unwanted atom. Conversely the rule models are closed under intersections and cl(D) is itself a model. This gives two genuinely different failure reports. Failure of (1) gives a new universal implication. Failure of (2) rules out **every** list of positive Horn implications in this signature on fixed orders, even an infinite one. Intersect the *tables*, not the coordinate vectors of the two copies. A stronger sufficient result would construct, for every closed D, a least positive copy whose induced table is D. Existence of a least copy alone omits the last clause.

**[H, exact fallback]** There is an exact extension criterion if an infinitary one is needed for proving necessity. Allow a countable well-ordered enlargement of the finite table. For each positive triple require each finite challenge to have a response there. For each missing ordered triple mark one finite challenge there and forbid every tuple that would answer it. Check responses with earlier positive triples as in `EarlierReflect`. Sufficiency is recursion uniqueness, followed by collapse to an ordinal and initial-segment agreement. Necessity follows by closing a set-sized segment containing the table under finite witnesses for positives and one bad test per negative, starting with its pins. See `ReflectionCondensation.induced_canonical`, `initial_agrees` and `ReflectionTernaryHull.countable_ternary_operations` [L]. Effectivity remains open. It identifies exactly which part of a proposed finite construction can be falsified by an omitted test.

**[J]** The first assignment should be the intersection theorem or a counterexample, with the single-omission test in parallel on the same constructions. Next prove or refute simultaneous attainment of the coordinate minima of the positive covers for closed D. A refutation needs two forced incompatible minima or another proof that the vector is infeasible. On success require comparison of marked least coordinates, including T on mixed names. On failure try naming a least last point together with a boundary type recording which omissions it permits. Do not assume the resulting hull is an initial segment.

### A correction about categoricity and what moves

**[L+H]** `RecursiveTriples.unique` already settles uniqueness on a fixed well-order for the exact biconditional. `ReflectionCondensation.initial_agrees` and `orderIso_agrees` settle coherence under restrictions and changes of ordinal presentation. The recursion is absolute on common initial segments of transitive models with the same relevant ordinals, since tests and the *finite restrictions* of responses are absolute. This is also the argument in `I1-G35-FIRST-SOURCE-AND-ABSOLUTENESS`, final section [S]. Asking again for those forms of categoricity spends a lane on a theorem we have.

Carlson's stronger comparison is across weaker ambient hypotheses. State the weaker class first. The implication from a triple to the finite response property alone admits the empty relation and even the truncation of the true relation at any roof, since old and image triples are earlier. To impose chain supply as well, a truncation above a supplied ω-clique retains that clique. This observation distinguishes ambient relations, without proving that their **cores** differ. For a serious categoricity theorem specify which extension and failure witnesses are available, then prove the least-name systems agree on their common initial part. A pair of admissible backgrounds disagreeing on a least marked table would refute it. Compare the actual `SoundHierarchy` hypotheses in A1146 `RnCategoricity` [L].

**[H]** T codes the ability to answer each finite challenge separately. Requiring one coherent downward responder on *all* challenges is impossible for a positive triple. It would induce an increasing map on the ordinals through b sending b to a < b, whereas every such self-placement dominates the identity. The elementary maps that justify T run **upwards**. For several moved points one must ask for one joint response for each test, and distinguish it from an upward map inducing these responses by elementarity. This is why I would call T the first moving **test language** and withhold any reconstruction claim.

### Seeds and indiscernibles [H]

Here is a sharper connection than an analogy with words. Let j be elementary between transitive models in which the ternary recursion agrees on the common ordinals. Suppose it fixes every ordinal below a, sends a to b, and sends b at least to c, where a < b < c. Suppose also the target contains the ordinals below c. Then **T(a,b,c)**. Indeed list a finite challenge below c, adjoining b. In the target its positive diagram has a realization below j(b) with b = j(a) at the distinguished position and the same lower parameters. Elementarity pulls that existential statement back below b with a in the distinguished position. The resulting finite map is the required response. Even the negative signs of the tested earlier diagram can be retained in this case. An arbitrary T responder has no such obligation.

* In a well-founded normal iteration the successive iteration map sends κᵢ to κᵢ₊₁. For the window conclusion one can use the following precise seed argument, which avoids assuming the value of that map on an externally computed next critical point. In a finite iterated ultrapower of V by one normal U, write κᵢ for the seed at slot i, numbered from zero. Ordered selection of slots gives an elementary factor between the two collapsed products by Łoś and integration of dummy variables. Use the first i+2 slots as source. Fix earlier slots and send i to i+1 and i+1 to i+2 in the target. Earlier-stage ordinals below κᵢ are fixed because they already have representations on the first i slots and the intervening critical points are at least κᵢ. Normality identifies each projection seed with the critical ordinal at that stage, and later steps fix it. Thus the preceding lemma gives the window. All finite triples of seeds follow. This uses the ordinary well-founded products and finite-support representation, not an abstract list of symbols. With a sufficiently long iterable system one can similarly move the second selected slot farther out. I need no global assertion here.
* For Silver indiscernibles use the elementary shift of L that fixes ordinals below the first moved indiscernible and shifts the next two named positions appropriately. Equivalently apply the lemma along the critical orbit of such a shift and then use indiscernibility in L for the parameter-free definable T formula on increasing triples. Absoluteness gives the same facts externally. The shift premise is the standard input used in A1188, “Hand proof”, citing Jech §18 [S]. No search for a ZFC source of indiscernibles is involved.

So the induced T-table on the pure seeds is **always the full increasing table** in this experiment. Its positive comparison loses even the distinctions of labelled words. This explains both why I missed a useful moving language and why it cannot replace the measure test. For components 1,3,6 start at T. For 2,7,11 retain the seed-subset tests of M2. A single joint exercise is to prove the factor-map lemma in a finite-support model and find which marked tests survive this forgetful map. For a normal measure, evaluating χ_A at the seed detects A ∈ U. Any difference of measures is visible to some such test. An independent lane classifying more words of fixed normal labels now looks unnecessary.

## 2. Which Wilken theorem is the consumer actually buying?

Write C for `coreBound`, A for `canonicalAnswer 2`, W for `Wilken2021.oneInf stdΩ`, O for the order type of Carlson's OT segment below D₀Dω0. Four quantities, four definitions. The immediate benchmark is C = W. We need W = O as well to quote it in the notation of my Q1. For endpoint indexing we also need A = C or a separate lower bound on A. I accept C = W as a finish line for the **height lane**. It is not the only possible proof of a Qi calibration.

**[L, new]** `Height.internal_test`. For every pure order-two presentation R and ordinal L,

    C = L  iff
    (Rich)  for every n > 0 there is an increasing n-point row-two chain below L,
    (Stops) for every x < L there is x < y < L with ¬R₁(x,y).

There is no test at L itself. In particular the statement requires neither a tracking chain *for* W nor the new part of Wilken 2021 Theorem 4.2.

**[L]** `Height.rich_iff` is exactly C ≤ L. A chain as long as a positive code covers it, hence bounds its minimum. Unmarked minima are cofinal in C. Conversely take the actual minima of `RnChainVeblenCube.chainCode`. Stops implies L ≤ C since C reaches every later point (some existing beyond-core work, `RnBeyondCore.coreBound_rowOne_all`, is useful). At C use the successor of a hard wall above x. This replaces W27's test reaching ω₁ with two entirely internal tests. It does not prove either at W.

**[S]** The best source for the split is Carlson–Wilken 2012, *Tracking chains of Σ₂-elementarity*, Thm 7.9(a,c), Cor. 7.11 and the proof of Cor. 7.14, pp. 63–66 of the journal pagination for the concluding argument. They use cofinally many minimal κ-points and maximal extensions at the |IDₙ| landmarks giving long row-two chains after omitting the initial value. Wilken 2018 *Pure patterns* Cor. 4.8–10 takes the fuller route through essential closure. Wilken 2021 §4 explicitly compares Thm 4.2 with the earlier restricted Thm 7.9. A defect in the formalized 2021 evaluator does not on its own refute either earlier proof. A1203 explicitly limits the refutation [L].

### Missing lemmas in descending order of importance [J]

**Via the repaired tracking machinery, my choice.**

1. Produce an explicit cofinal family of supported one-entry roots rᵢ < W and prove **native** Min1(rᵢ). Cofinality here means for every x < W some rᵢ lies strictly between x and W. Then y = rᵢ proves Stops. A cofinal family of hard walls with room for a successor works too. For A = W strengthen this to a strictly increasing family of minimal roots indexed by **all** ξ < W. Below C they index distinct closed components [H, A1048 and `RnKappaIndex`]. Mere cofinality would miss this last conclusion.
2. For each n build a supported maximal extension below W with at least n appropriate nodes. Verify strict growth and the **native positive row-two edges** along them. Consecutive edges suffice by `RnBeyondCore.rows2_trans` [L]. Textually the missing bridge is the relevant case of 2012 Thm 7.9(c) plus the |IDₙ| construction. No proof that these are the *first* chains is needed.
3. To prove these semantics, close precisely the reference sequences, comparisons and witness constructions used by (1) and (2). If pursuing the general evaluator route, the inbox `2026-12-17-dot-wilken-closeout-0130.md` [S] still leaves the nonbase ε principal gap and principal monotonicity (W211/215), the singleton and ν parent estimates and hypotheses of W212/214, relevant incomparable-chain clauses of 3.83, assignment 3.89 and native row identification. The 2018 *Tracking Chains Revisited* Lemma 4.6 and Cor. 4.7 comparison must work with the repaired scopes. Do not schedule the whole list before checking which cases the two families encounter. A failed native minimality or chain-edge test rejects that family. It need not reject the ordinal equality.
4. Compare W with O separately by mutually bounding the finite collapsing stages with a proved translation of closure operations. `Wilken2021OneInf` defines W as a supremum of `thetaSup` values. Its header explicitly excludes reading it as the single application ϑ₀(Ω_ω) [L for definition, S for warning]. A label imported from the literature cannot perform this conversion in Lean.

**Via double trees.** The inbox file `2026-12-16-RnDoubleKruskalBuchholz.lean` actually contains `lemma_4_2_3` (line 966) as well as `theorem_3_9` and `corollary_3_12` (lines 4489–4525) [S, inspected source]. Do not reassign the finite-subscript lemma. Finish the well-order reduction by checking the segment comparator, zero case, term-tree construction and transfer to ordered positive codes as in REPORT D1. Carlson 2017 Thm 4.1 uses exactly the implication “tree cover implies term comparison” [S].

For the height one would **still** need a new theorem making the resulting native least values strictly increasing with terms, or another lower embedding, and a new upper assignment bounding all pointed least names by O. Neither follows from that implication. [H] Even on ℕ ordered by equality-or-size an order-reflecting-on-covers encoding says nothing about a separately given monotone valuation, which could be constant. More concretely, two incomparable codes can have comparable or equal least tops. An upper assignment must in addition control predecessors inside components. I see no draft of these arguments in the reduction. My earlier P1 was a sufficient pair of inequalities, not a claim that the double-tree file proved one. Use double trees for D1, **drop the independent double-tree height lane**. My confidence in the route comparison is high, in the size of the restricted Wilken proof only moderate.

## 3. F versus the diagonal

**[L for conventions]** Put Sep(r,K) iff `evalL K (uL r) ≠ 2^K`. With total F, the repository's F(r) = `sig H (uL r)` is the *last identity* level, one less than the first separator (`AppDyadicCritical.sig_zero`). Thus a separator ≤ B is equivalent to F(r) < B. Without totality ask for a separator directly. A1176 `identity_through_output` and `single_level_total` give the forward finite comparison. The bound on an individual output uses F(m+|P|), with a shift depending on the tape. A1066 gives eventual domination at the same index for a fixed **stable** tape under total F.

Write, for certified complete finite batches on valid tapes and positive inputs,

    D(n) = max f(P,n)         over |P| ≤ n                 (your draft, n ≥ 2)
    Q(t) = max f(P,m)         over |P| + m ≤ t            (my F1)
    S(n) = max f(P,m)         over |P| ≤ n and m ≤ n.

Include 0 for an empty batch. Unrestricted m at fixed length would have no maximum, already by `Computes.input_lt_output`. Finiteness with the displayed bounds follows from `RawBLPWellFormed.RowAt`. [H] D(n) ≤ S(n), Q(n) ≤ S(n) ≤ Q(2n) and max {D(i) ∣ i ≤ n} ≤ S(n), taking D(0)=D(1)=0. Equality in the last comparison would require an argument. For stable tapes D and S agree by `Computes.input_strictMono` [L]. I would not assume general monotonicity. A diagonal bound with monotone g gives F1 with h(r)=2r. General primitive recursive rescaling h need not give your same-index bound. In a weak base the deductions use evidence of the larger batch or totality to obtain it.

**“Fixed function” needs teeth. [H]** If F is total, g(u) = 1 + max of F(i) for i ≤ u works, even as a total computable function, since D(n)>n for n ≥ 2, the range under discussion. Its proof of totality has already used the conclusion. My choice is a specified primitive recursive g and a proof from finite computation traces of

    every complete D(r)-batch with maximum u has Sep(r,g(u)).

Use r ≥ 2 with separate initial levels. For a weak-base reversal specify where the finite-batch collection is proved. Monotone majorization is primitive recursive, and `AppFiniteCriticalAction.sigN_zero` [L] makes a bounded search equivalent to this single table test. A yes gives the claimed conditional result via A1360 `ranked_of_longCharts`, `longChart_below` and `QiEvaluatorTotality.lean`’s `qi_total_of_general_i1` [L]. A proof of an inequality **assuming total F** only compares growth.

### New exclusions [L, Diagonal.lean]

* `Diagonal.overhead`. For every primitive recursive g there is a constant c such that any successful computation f(P,m)=w on **any valid tape**, with m+|P|+c ≤ r, forces **every** separator K for r to satisfy 2^g(w) < K. No stability, rank or totality hypothesis.
* `Diagonal.advance`. For each g there is d such that on a stable tape the same conclusion holds if, for some x>0,

      m ≤ T_{d+2}(x)       and       x + |P| + d + 3 ≤ r,
      T₀(x)=x+1,           T_{j+1}(x)=Tⱼ iterated 2^x times from x.

  At m=r this already excludes every stable tape leaving d+3+max(1,⌈log₂ r⌉) spare positions. T₁(x) = x+2^x and higher levels dominate it [H]. The actual exclusion is stronger. This is uniform over growing families, unlike the fixed-tape argument.

The proof appends successor rows. A separator at r supplies the run of the padded tape at any admissible smaller cost by `uL_nonzero_earlier` and A1176. Each successor runs at least twice. The first branch retains the given output, further iterations dominate the tower starting with ordinary successor, and d+2 rows absorb Ackermann level d applied to that output (`Diagonal.absorb`). Only the advance variant asks to move the original input upward. This is where stability enters.

**[H]** This gives two cheap filters. First, no converse can be paid for by Q(r−c) for c sufficiently large for the proposed g. Second, under totality of the batches, g(Q(t)) is absorbed by Q(t+c) whenever the maximum comes from a computation, just by padding its attaining tape. Thus the flexible F1 question with primitive recursive input rescaling can dispense with postprocessing altogether, up to a constant increase in the budget and finite exceptions. One cannot do this to D at the exact same index. A separator proof for D must beat the advance test on every stable maximizer. A shorter stable representative numerically dominating D(r) with the stated room, even at a single r for that g, would defeat it. A uniform such compression with unbounded suitable savings would kill all primitive recursive g. I have no such compression theorem.

**Estimate [J].** I lean against the same-index primitive recursive bound, roughly two to one against, with low confidence. The positive proof would have to convert *failure* of separation into an unfinished computation or into an output exceeding the alleged maximum. Current transport runs the opposite way. The negative proof faces the entire last band of lengths and potentially unstable maxima. I have no comparable judgement on unrestricted F1. The cheapest next test is to prove or refute the following sharpening for a proposed monotone g. If identity persists at g(u), can one construct from the certified batch a valid tape of length ≤ r with output > u at r, using one finite table and its actual saturated action? A yes settles that g. A completed batch still at identity refutes it. For the negative programme target a compression into the advance range, including a proof covering unstable tapes. Do not run an open-ended diagonal census. No finite sample refutes existence of an unspecified g.


**A concrete one-step test [H, proposed inequality J].** At level N let p(N) be the least k ≤ N for which `actN N gen k = N`. It exists by `actN_cap` and the action is monotone. By `uL_finite_succ`, separation at r+1 is exactly `sigN N (uL r) < p(N)`. Try the stronger local inequality

    g(D(r)) ≤ p(g(D(r+1))).

Together with one initial separation it suffices by induction. Indeed a separator at level g(D(r)) puts the clipped signature of uᵣ at every larger level strictly below g(D(r)), by `sigN_project` and `sigN_zero`. Also p(N) ≤ N. This argument requires no monotonicity of D. The inequality compares the first saturated **generator action** with two batches, without evaluating an unknown F entry. A violation rejects this sufficient test only. For a fixed g the exact negative certificate is the batch and failure of Sep above. I would give the lane this one-step inequality and the compression test as the first stopping points.

## 4. Other objections and changes to the pruning

**Relative constants.** Carlson 2001 §13 p. 63 explicitly restricts the constant cut to an additively indecomposable ordinal. Wilken 2021 p. 6 locates the dilator-like uniformity and Montalbán question in **additive** R₁⁺, and his discussion of Tτ on p. 3 uses addition [S]. The proposed “next epsilon” is unsupported by these citations. The unrelativized additive target already belongs with 1^∞, not ε₀ (Wilken p. 6). Name the signature, whether the rows are recomputed, the treatment of constants missing in a prefix and whether all unnamed points must lie above the base.

**[H, a countertest for one natural pure convention]** Take τ = ε₀. Name each ordinal below τ by a singleton predicate, recompute the pure one-block row with these predicates, and require the free tail of a finite pattern to lie at or above τ. Then the tail, including its first point, is isomorphic as an ordered row structure to the ordinary pure tail starting at ω, via τ+ξ ↔ ω+ξ.

* Every source u < τ loses every strict edge, witnessed by existence of a point satisfying the predicate for u. In the ordinary comparison structure every finite source likewise has no strict edge. There are no proper edges from either lower part into its tail.
* Induct on the upper tail coordinate in the one-block test. On both sides finite challenges with parameters reduce to a finite ordered row diagram in the tail and finitely many lower points. Lower points have only order and equality to preserve internally. For the direction from the named structure to ordinary witnesses, place the finitely many lower tests and mentioned names in order in ω, identifying equal points. In the reverse transfer preassign lower parameters and all lower points of the challenge, including the finitely many mentioned names. If a witness moves a tail point into the lower part, choose its counterpart above those finitely many points, in order. Such moved points form an initial portion of the tested tail and have no strict incident row edges in the witness. This preserves all signs and avoids the named singletons. Both lower parts have space above any finite set. Earlier tail rows agree by induction. This proves the claimed isomorphism.
* Every finite pure tail diagram has an exact copy in [ω,ε₀). Fix ω as a parameter and reflect the full finite diagram below ε₀ from any sufficiently large segment. This works because ε₀ ≤₁ ∞ (Carlson 1999 §2 Lemma 2.20 [S], A1249 `RnCarlson1999GlobalR1.epsilon_mul_unbounded` at η = 1 [L]). The parameter keeps all witnesses in the tail. Transfer back by the isomorphism. Hence every such table has a copy strictly below τ+ε₀, so any coordinatewise least copy satisfies the same bound. This is ε₀·2 < ε₁.

This refutes the guess under that convention. If one changes the convention the analysis must be redone. I would retain the **functorial** question. A sharp first target is preservation of least supports under relabelling an embedding of finite sets of named generators, then the range condition for the induced map on names. Values of the object on ordinals alone cannot establish either.

**What I would save from your list.** The one common reflection rule for mixed summands in LU-A-Q14 asks for a uniform rule across two families (see `CONJECTURES.md` lines 372–375). It could test a compositional compiler. Keep it only as a failure case for the compiler. Q12 likewise mixes a rank family with least sizes, and the later C7/T12 developments must be read before reopening any of it. Keep the actual lower cut and wall-shift laws used for Height or P3. Drop the race to the next ordinal block. Retain cap data only where they compute a transition on actual names or test a realized iteration. The cap route solely to rank existence stays parked. The user's entire shelf remains untouched.

**What I now drop from my own active list.** The independent double-tree route to height, the first exact `p_init` separator at B·ω^ω, a general numerical norm before a compiler has failed on an actual step, and an independent fixed-word classification effort. The first has no usable leastness lemma, the next two lack immediate consumers, and the last loses too much information. Reopen them respectively on a new native valuation theorem, a motion prediction for the named tape, a specified descent bound, or dependent labels visible to comparison. My generic bag-amalgamation experiment C1 is displaced by the concrete T intersection and pinning tests. Reopen it for a simultaneous row obstruction those tests cannot express. A generic category T1 should wait for a transport to explain. I keep the aliasing obstruction as a design constraint.

**Two draft items already spent.** Write B for the checked rank ν of bo. [L, new] `Offset.same` and `Offset.next` give two valid stable one-row extensions. Appending `([0,8,9],1)` leaves the rank B unchanged by deletion. Appending the successor row gives B+1. This refutes “patterns extending p_BO have larger rank”. [H] If B = C, a tape at C is already outside the pointed core and the first strictly larger rank is C+1. Bigger blocks are in `Road.lean`. If “first” means fewest rows, that is the very resource problem the draft parks. The remaining issue is a *semantic* distinction between what these larger witnesses preserve.

## 5. Remaining disagreements

* T should be the first concrete moving recognition problem. I do not yet call it the canonical structure for moving embeddings. The full seed table cannot distinguish measures, and finite responses do not assemble into a downward embedding.
* I would make intersection closure the decisive test for any Horn recognition programme. Adding the missing implications and immediately assuming the new list complete risks repeating the same error.
* C = W is an excellent local objective. I do not accept C = W, A = C and W = O as one theorem under different names. In particular the compiler cannot be certified merely by identifying C.
* I doubt the exact diagonal bound and would not give an unrestricted F search a permanent lane. I would keep an explicit finite separator test.
* The next-epsilon guess and the case for starting a general relative-core library are both premature. The first source-guided relative question needs the additive base specified.

## 6. Proposed joint order of work

**Four active assignments, only two substantial proof developments at the outset.** This is about a third of my earlier list if the separate P1 routes, numerical and compiler tracks, M1–4 and T1 are counted separately. If only three lanes are available, run the F test as a short rotation through the first lane.

| Order | Assignment and first deliverable | Decision and next consumer |
|---|---|---|
| 1 | **Qi cone.** Prove a uniform bound for the operation taking one gain floor to the next in a fixed finite-stage collapsing system. Specify the term operation and its action on a witness. | A bound uniform in the floor opens Q1's upper induction. A term escaping the proposed stage rule kills that rule. Then seek the reverse cofinal simulation. Keep the cone even if the named calibration changes. |
| 2 | **T recognition.** Take finite windows as input. Prove intersection closure or find an incompatible pair of tables. Use the two new extension rules in the single-omission test. | An intersection failure forces a different syntax for omissions. Success plus single omissions yields recognition. Follow with simultaneous minima, marked comparison, then joint pins. Use iteration seeds as the first interpretation test. |
| 3 | **Pure R₂ height.** At W choose the two witness families for Rich and Stops. First deliver their precise guarded-domain obligations and a proof of a native row claim on one family. | Fund exactly the Wilken repair those obligations use. A failed witness changes the family. Once C = W is in hand, compare W to OT and strengthen the roots to establish the needed endpoint range. |
| 4 | **Short F test.** Pick an explicit monotone primitive recursive g. Attack the one-step p inequality or compress diagonal maximizers into the checked exclusion range. | A uniform positive inequality and base case suffice. A failed test is recorded at its proper scope. Release this slot to D2 if neither direction yields a new general implication. |

**Next queue.** D2's base-theory verification and P3's signed-wall proof are independent of all four and can replace a blocked lane immediately. P2 up to φ(2,0) is also independent of full height. Use it as the fallback within the Qi lane if the floor construction stalls. D1's double-tree reduction needs no Wilken theorem. Its transfer to actual Candidate A diagrams does need a specified extraction preserving live incidences. A realised T comparison with several pins feeds M4, while the loss of measure information motivates M2 before real coiteration M3. Neither requires computing C. The broader strong, Woodin, supercompact and rank-into-rank branches stay in REPORT as admission tests, with no separate staffing until a representation and comparison theorem works on one moving example. The eventual Track A result must explain a transport across these examples. A common ordinal at one cut cannot do that job.

