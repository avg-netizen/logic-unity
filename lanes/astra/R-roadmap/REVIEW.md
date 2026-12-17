# Exchange 2 · Review of ROADMAP-DRAFT.md

Line numbers refer to the 135-line draft. Quoted blocks and tables are proposed replacement text. I would change the first test in DIAGONAL, move the pure part of DOUBLETREE out of open discovery, and restore the missing links from Qi to motion and from the two height calculations to a comparison. These changes leave the four active slots intact. [ReviewStep.lean](ReviewStep.lean) checks the new DIAGONAL lemmas against the integrated library with only propext, Classical.choice and Quot.sound.

## 1. DIAGONAL · withdraw the compression route I suggested

**Replace lines 73–76.**

> **Question [open], components 4, 8, 10, 12.** Is there a single primitive recursive g such that for every r ≥ 2 and every complete batch of successful computations of f(P,r) for all valid tapes of length ≤ r, with maximum D(r), we have Sep(r,g(D(r)))? Here Sep(r,K) means `evalL K (uL r) ≠ 2^K`. Include all valid tapes, including unstable ones. Prove this from the finite traces without assuming total F. [hand] At r = 0,1 use the direct separations at levels 1,2. [Lean] By `sigN_zero` this tests success by the specified level. When F exists in the last-identity convention it says F(r) < g(D(r)).
>
> **Payoff.** [hand from Lean] For each length the increasing rows and their prescribed last entries and step sizes give an effective finite list. A-R1360 plus `qi_total_of_general_i1` supplies complete batches under the finite long-chart hypothesis, met below the first ω-Erdős cardinal if one exists. A positive answer then gives total F. Specify the base and prove batch collection there if claiming a weak-base implication.
>
> **Short assignment.** Pick a particular monotone primitive recursive g, put b(r) = g(D(r)), and test the base Sep(2,b(2)) and the uniform step
>
>     actN (b(r+1)) gen (b(r)−1) < b(r+1)       for r ≥ 2.
>
> [Lean, lane `ReviewStep.sufficient`] Together they suffice given the sequence of bounds. [hand] To apply the induction at r use complete batches from 2 through r. This proves the prefix version and suffices for the totality implication. For the single-batch statement also derive the needed earlier evidence or give a direct argument. A failed step rejects this stronger test only. A complete batch with identity at b(r) rejects that g. A negative answer to the question requires defeating every primitive recursive g. Stop after a general implication, a counterexample to the specified test, or one rotation without either. Return the slot to WEAKBASE.

**Why.** [hand] For M > 0 the step from M to N is exactly M ≤ p(N) in REPLY §3, by monotonicity and saturation. More revealingly, [Lean, `ReviewStep.test_iff`] it is equivalent to propagation of separation from level M to level N under left application of the generator **for every term**. The dyadic at M−1 witnesses necessity. Only the generator orbit is needed for the question. This distinguishes a failed local test from a genuine negative result.

**Insert in Pruned.**

| Pruned | Why | Reopens if |
|---|---|---|
| Compressing a diagonal maximizer into `RoadmapDiagonal.advance` | [Lean, lane `ReviewStep.short` and `advance_excluded`] Every maximizer in a complete batch has length exactly r. Even at a changed input, every stable output meeting the advance hypotheses is strictly below D(r). | A different resource comparison is specified, for example a theorem using unstable tapes at changed inputs. |

[hand explanation] For a shorter tape at r, its successor extension also occurs in the batch and runs it at least twice. For the advance case, run the padded tape **inside the batch at r**. The first iteration reaches at least the proposed shifted input, the second covers the old output by stability, and there is still room for a strict successor. I missed this obstruction in REPLY. The exclusions against separators in A-R1418 stand. They give no negative evidence from short representatives of a maximizer. I still lean against the exact bound with low confidence and would drop the numerical odds.

## 2. DOUBLETREE · both directions have a paper route

I overstated the open upper problem in REPORT D1. **Replace line 87 with this row.**

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| DOUBLETREE | [hand, argument in REVIEW §2] Over ACA₀ the WQO of nonempty pure order-two codes under positive order-preserving covers is equivalent to uniform Π¹₁ reflection for Π¹₁-CA₀. Check the uniform proof construction if formalizing this control. The research target is transfer to realized Qi diagrams. | 5, 8, 10 | Extract live copy ancestry and pin images at witnessed cone stages. Prove the double-forest laws or exhibit a violating transition. For an upper reduction send diagrams to codes so a code cover lifts. For a lower reduction realize term trees so a diagram cover forces term comparison. Report the directions separately. |

**Paper argument to retain with that row.** Let U be Π¹₁-CA₀. Use natural-number codes for countable quasi-orders and finite patterns.

* [hand] Give a finite double tree the depth-first preorder of its first tree with a fixed tie-break. Subtrees are intervals, so the first row respects the added linear order. The second respects the first by definition. This is primitive recursive. Forgetting the added order sends a positive code cover to a double-tree cover. Thus code WQO implies double-tree WQO. [source] Carlson, *Analysis of a double Kruskal theorem*, opening definitions and Thm 5.1(1), gives the lower bound over ACA₀.
* [source] Carlson, *Generalizing Kruskal’s theorem to pairs of cohabitating trees*, **journal** version, Lemma 3.4, Thm 4.1 and §6 p. 47, gives the bounded-height step and explicitly derives the desired covering conclusion from reflection for KPℓ₀. [hand] Here is how to use U directly. Write P(n) for the labelled bounded-height assertion of Lemma 3.4 restricted to coded countable labels. U proves the **single step** ∀n ((∀k<n P(k)) → P(n)). In the minimal-bad-sequence argument form the set of finite prefixes extendible to a bad sequence by complementing a Π¹₁ comprehension instance relative to the label order. Recursively choose the least next size allowing continuation and then the least code. This gives precisely the prefix minimality used in Claim 2, since splicing in a proper smaller subtree at that position contradicts the choice. The same argument with word length gives Higman. The families of subtrees, finite lists, sums and products and the restricted labellings in the two cases of Lemma 3.4 are arithmetically coded from the sequence and the order. The grafting checks are finite (compare A-R1248 `LPat2.lpat2_boundedHeight_wqo`). The lower-height hypothesis applies also to the new countable label order. No choice of a sequence of sets of increasing complexity is needed.
* [hand] From the fixed step proof, primitive recursion on n builds U **proofs** of ∀k<n P(k), then of the singleton-label bounded-height statement at n. ACA₀ verifies the proof codes by arithmetic induction. Reflect just the last, Π¹₁, statements uniformly in n. Reflecting P(n) itself would be a complexity error. If any later pattern has a row-two chain as long as the first pattern, it covers the first in increasing order. Otherwise the tail has bounded height and the reflected theorem applies. Compare the analogous proof-code move in Carlson 2017 §5, `(***)` and Lemma 5.2.

This is a hand metaproof, with no use of an unformalized equivalence of reflection schemas via mere equiconsistency. A-R1197 and A-R1248 are ambient Lean results. Neither checks the weak-base argument. No transfer to induced covers, arbitrary labelled unbounded heights or realized Qi stages is implicit. The control proof does not need a new order-sensitive reduction to double trees, an OT valuation or HEIGHT.

## 3. Scope and grades of the stage table

**Replace lines 17–30.**

> Carlson’s order-two benchmark consists of recognition, unique pointwise-least copies, computable comparison of names and invariance on common covered patterns. [source] Carlson 2009, *Patterns of resemblance of order 2*, introduction and Thms 14.10 and 15.13 and Cor. 15.14, and Carlson 2011, *Categoricity for patterns of order 2*, Categoricity Theorem and Cor. 0.8. The 2009 comparison uses a computable arithmetic base and a computable domain of covered pointed patterns. In 2011 the conclusion is an initial segment under (a)–(d). Arbitrarily long finite second-row chains give full agreement. Carlson 2001 §13 proposes structures “with embeddings which move ordinals”.
>
> **Completion criterion [proposal].** At each intended level specify the base, witnesses and morphisms. Require a recursive finite calculus, the four benchmark results with explicit hypotheses, representation and reconstruction of the claimed semantic data, and comparison under iteration where relevant. Give a combinatorial principle for the specified covers or a justified restriction, two-sided strength bounds over a stated base and an actual proof transformation. Track A also requires a common construction recovering its four families and deriving transport between them. The rows below organize work. They assert no chain of implications or consistency strengths. Pure higher rows and changes of arithmetic base are independent controls.
>
> | Stage | What it tests | State |
> |---|---|---|
> | 0. Pure R₂ | Initial-segment inclusions | [Lean] All four **pure versions** below. The pointed height and the type of unmarked maxima still need independent calibration. |
> | 1. One designated move | `RecursiveTriples.T` asks for a response to each finite positive test with b sent to a | [Lean] Recursion, uniqueness on fixed well-orders, two further laws and a four-point refutation of the shorter list. General recognition open. |
> | 2. Joint moves and Candidate A | Simultaneous pin requirements and their interpretation on Qi rows | [Lean] A-R1360 gives raw rank existence under finite long charts, available below the first ω-Erdős cardinal if it exists. A-R1158/1247 give a local native classification and signed solver through ω^(ω²)·3. Global least copies, comparison and a general translation from joint T tests remain open. |
> | 3. One normal measure and Mitchell order | Seed evaluations, dependent measure names, comparison | [hand] REPORT M1–2. [Lean] A-R1144–45 give conditional reconstruction results and A-R1377–78 give abstract comparison results. Representation and comparison on actual iterates remain. |
> | 4. Strong, Woodin, supercompact | Extender coherence and strategies, or fine normal measures | Proposed admission tests in REPORT §VI. |
> | 5. I3 and I2 | Rank-fragment embeddings and a separate extension problem | [Lean] On the application side, total Laver F implies total numeric Qi f on valid tapes at positive inputs. No I3 or I2 reconstruction follows from that implication. |
>
> **Pure scope [Lean].** For nonempty finite ordered codes use `RnCarlson313.pattern_iff`, `coord_covers`, `exact_rows` and `RnCategoricity.ofHierarchy_isPattern`. In a pure presentation admitting rows 1 and 2, `RnAllRowCore313.all_row_coreAgreement` and `RoadmapPins.least` give exact coordinates least even against escaping positive covers. `ComputablePointedPresentation.comparison_computable` and `comparison_correct` compare pointed names, and `RnCarlson313.test_correct` compares least tops. For a general `SoundHierarchy`, `RnCategoricity.categoricity_orderTwo` identifies its core with an initial segment. `bValue_le_iff_test` applies to covered codes. `categoricity_full_of_all_covered` requires coverage of all core seeds.

[hand] For example the restriction to a one-point initial segment is sound and cannot cover a two-point pattern. The arithmetic-base version of Carlson 2011 should retain its source grade. Also `RecursiveTriples.Act [a,b,c] 1` and a native three-point fact are **different predicates**. A-R1158 `exact_through_triple` requires step at least 2 on its interval, whereas `RecursiveTriples.act_triple` uses step 1. This is a reason to require the interpretation in stage 2.

## 4. CONE and HEIGHT · make the connection an assigned theorem

**Replace lines 32–38.**

> **What changed.**
>
> 1. Write B = `BOGainSeriesValue.ν` for the rank of `p_BO`, C = `coreBound` for the pointed pure R₂ height, A = `canonicalAnswer 2` for the order type of its unmarked least maxima, W = `Wilken2021.oneInf stdΩ`, and O for Carlson’s OT segment order type strictly below D₀D_ω0. [Lean] A ≤ C. Valid stable tapes attain B·ωⁿ for n ≥ 0. [hand from `RoadmapCone.required_room`] If B ≥ C, even allowing ties to split, no reading into either initial segment can preserve all strict rank comparisons. [Lean] The ranks on paths from the positive children of `p_BO` are exactly [0,B). This is the domain we will compare.
> 2. [hand] Enlarging a scalar rank need not detect stronger embedding data. In well-founded finite iterations of one normal measure the **induced T-table on the bare successive seeds** is the full increasing table, independently of the measure. This rules out recovering the label from that table. Extra parameters and subset tests change the question.
> 3. Equal order types give an abstract isomorphism. A longer well-order contains a copy of a shorter one. Neither fact specifies an effective translation or transports witnesses. For the programme require computable comparison-preserving and reflecting translations or a proved operation on witnesses commuting with the proposed comparison.

**Replace lines 45–50.**

> **Claim [conj], components 6, 8, 10 and Track A.** B = O. By `BOCalibrationEndpoint.calibration_iff` [Lean] we need both gain(2^(m+1)) ≤ O for every m and, for every term t of the segment, some m with |t| < gain(2^(m+1)). A gain above O or one term bounding all fundamental gains refutes the equality.
>
> **First deliverable.** Give a uniform rule taking a bound and witness for one floor to a bound and witness for the next, with a proved base case and closure in the chosen OT system. Translate the collapse used in `gain2_eq_psiS_svoOmega` before identifying it with an OT term. Use `gain_mul_omega_le_next` and `RoadmapCone.cone_iff`. Failure of one rule rejects that rule. A successful upper induction leaves the cofinal simulation of the finite-subscript constructors.

**Replace lines 65–70.**

> **Needed by 3, 6, 8.** Calibrate the pointed height independently of Qi. [Lean] By `RoadmapHeight.internal_test`, for pure order-two rows, C = W iff both tests hold.
>
> * **Rich** requires strictly increasing row-two chains of every positive finite length below W.
> * **Stops** requires for each x < W some x < y < W with ¬R₁(x,y).
>
> A strictly cofinal family of native ≤₁-minimal points below W suffices for Stops. Support in the repaired evaluator is a construction choice. [source] Use Carlson–Wilken 2012 Thm 7.9(a,c), Cor. 7.11 and the proof of Cor. 7.14. Choose two witness families, list the guarded lemmas they require and prove a native row claim on one. Repair only what they use, including any needed instances of assignment 3.89. A failed family rejects that construction. A failed test refutes the equality. Stop the import at C = W.

**Add to Later.**

| Name | Target | Inputs |
|---|---|---|
| HEIGHT COMPARISONS | Establish W = O by comparing collapsing stages in both directions. For an unmarked target establish A = C, for instance by constructing a strictly increasing family of component endpoints indexed by all ξ < C. Use `RnKappaRecursion.unmarkedOrderType_eq_coreBound_tfae` [Lean]. A smaller endpoint type forces a restriction or pointed names. | Independent comparisons. Combine B = O, W = O and C = W for the pointed match. Add A = C for the full unmarked match. An effective full comparison still needs translations. |

[hand] The draft’s “any two long enough well-orders” is false, already for ω and ω+1. The implication for Qi uses the actual lower bound on a strictly monotone reading. Mere cofinality of the unmarked names is insufficient to establish A = C. A-R1048 already gives cofinality and proves the unmarked range is a proper subset of the pointed one.

## 5. TRIPLES and the last two bullets of disagreement

**Replace lines 54–61.**

> **Conjecture, components 1, 3 and later 9.** Assume arbitrarily long finite increasing lists satisfying T on consecutive triples. On a fixed finite linear order, the induced tables are exactly the increasing ternary relations closed under downward roofs above the middle point, `fuse_at_roof`, `fixedPair` and `incoming`. Necessity [Lean]. Completeness open. Take windows as input throughout. No G35 supplier work.
>
> **First deliverable.** Are realizable tables on the same ordered positions closed under intersection, allowing different realizing tuples? Give a proof or an incompatible pair. Also test single omissions. Given ordered demands D, for each triple e outside their five-rule closure, is there a realization containing D and omitting e?
>
> **Decisions [hand].** The full table is available by the finite version of `windows`. Intersect one witness table per unwanted triple. Thus intersection and single omissions together are necessary and sufficient. A failed single omission yields another universal implication. A failed intersection rules out every positive Horn description in this signature on fixed orders. Try disjunctions, explicit negative information or an expanded language.
>
> **Next.** Ask first for a simultaneous pointwise minimum among positive covers, then whether it realizes the closed table exactly. Failure of exactness leaves the minimum among exact copies open. Require computable comparison and both signs of T on mixed marked names. For categoricity specify weaker ambient axioms and test agreement on common generated names. [Lean] `RecursiveTriples.unique` already covers the exact recursion on a fixed well-order.
>
> **Independent interpretation test.** Verify ordered slot selection between well-founded finite iterates of one normal measure and its action on the earlier parameters and seeds. [hand, REPLY §1] For elementary j between transitive models agreeing on the ternary recursion, with a < b < c, all ordinals below a fixed, j(a)=b and j(b)≥c, pulling each finite positive challenge back by elementarity gives T(a,b,c). This yields the full seed table by shifting slots. Test the added evaluation j(χ_X)(κ)=1 iff X∈U at the first ultrapower. Distinct measures already differ on some X. The problem is which named subset tests and pullbacks suffice in a recursive presentation.

**Replace lines 127–129.**

> * **How much T means.** Claude sees the first moving analogue of R₁. Astra would call T the first moving test language. Finite downward responses cannot form a single increasing map on the whole segment sending b to a < b. Upward elementary maps can still justify them. The table on bare iteration seeds forgets the measure. Recognition alone settles neither reconstruction nor the choice of language.
> * **Starting on measures.** We can start the seed test immediately within TRIPLES. Astra would prioritize intersection and omissions for the main proof effort and would defer a separate measure lane until there is a concrete test of transport or reconstruction.

The second bullet is a scheduling preference. I never intended the table theorem as a prerequisite. The statement about all seeds should carry the hypotheses above also when quoting A-R1418. On a fixed well-order the inability to assemble the downward maps follows because every increasing self-placement of an ordinal dominates the identity [hand].

## 6. WEAKBASE, WALLS3 and COMPILER

**Replace line 80 and rows 84–86.**

> These first steps can start without any of the four active results. Downstream uses have additional inputs.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| WEAKBASE | Verify in RCA₀ that absence of an infinite labelled unit-forest path is equivalent to absence of an infinite descending sequence for `NoteLess` on `admissibleC`. Verify linearity there. Also derive the latter absence from absence of infinite literal raw paths from valid seeds. | 4, 8, 10 | Base-theory derivations or separation over that base, for example by a model. Locate missing induction bounds as intermediate work. |
| WALLS3 | Formalize REPORT P3’s signed-wall lemma [hand]. In pure R₃ below `coreBoundN 3` decide whether every least last point of a nonempty finite induced diagram is the least last point of **some** finite positive demand. | 1, 3, 6, 9 | A new signed table at H while every positive problem realizable through H has a copy with last point < H, or a proof every such debut has a positive certificate. |
| COMPILER | On each admissible normalized compressed unit notation t below φ(2,0) compute an original code c with `pattern 2 c` and `valueIndex` of its least top equal to the denotation of t. Exhibit the top and component root, and prove the witness operation for serial addition in range. | 3, 5, 6, 12 | A verified compiler or an obstruction to effective selection. One failed comparison rejects one constructor. Transfer of forest embeddings to covers is a further test. |

**Add immediately below the queue.**

> [Lean] A-R1184 `UnitForestOrdinalFreeReversal.no_labelled_chain_iff` gives the ambient chain equivalence. A-R1201 `UnitForestPrimitiveRawEmitter.raw_oracle_reduction` already computes the actual raw steps and labels without a path choice, using the zero-trim machinery of A-R1202. Use that emitter. [hand] Relative primitive recursion, bounded searches and Δ⁰₁ comprehension for the output graphs suffice for the chain transformations once the local arithmetic laws are available in RCA₀. Audit those laws first, especially the cut and challenge bounds and the transient counter. The formal assertion concerns paths with arbitrary set parameters. Do not infer a converse for arbitrary raw tapes.
>
> **PA application, separate test.** Give a proof transformation over PRA taking a hypothetical PA contradiction to a controlled descent in the ε₀ subgrammar of these codes. Require the actual comparator and account for neutral steps. A bad cut step refutes that assignment. Keep uniform reflection separate from a single consistency result. This test can start independently of the RCA₀ audit.

An induction instance unavailable in RCA₀ can defeat one proof without separating the statements. The exact label condition is ∀n, `edgeCode` on the current code, current label and next code returns true. The bounded scanner spends at most `stepsC` plus one edge per descent. For WALLS3, the positive relaxation of the **same** table can occur earlier. That alone does not give a counterexample. For COMPILER, ordinal index and ordinal top are distinct observables.

## 7. Dependencies and omitted consumers

**Replace lines 89–100, also inserting HEIGHT COMPARISONS from §4.** These are proposed targets. The last column lists inputs to the indicated proof, with scheduling choices marked separately.

### Later work

| Name | Target | Inputs and decision |
|---|---|---|
| JOINTPINS | Require **one response per challenge** meeting all designated pin equations at once. Compare this with the native row witness and the pin equations in `DiagramRecursion.Pins` on a specified Qi row family. Test recognition and simultaneous minima for that language. | Start with the one-pin semantics. TRIPLES guides recognition. A joint obstruction can be found before the full table theorem. Test whether separately realizable moves admit that joint witness. |
| DESCENT | Decide rank comparison on certified cone paths. On a family with genuine completion, control a strict child by a computable fundamental-step index with an explicit input and size bound. Account separately for neutral calls. | Use the literal paths and a chosen notation. The normalized unit fragment supplies a first test. Full identification with OT needs CONE or another range proof. COMPILER only supplies a restricted comparison. |
| INVARIANCE | Under stated weaker axioms verified in the intended backgrounds, compare the generated systems of least marked names on their common part, including maps on overlaps. | Needs names and the specified extension and failure witnesses. A difference in a least marked incidence separates the backgrounds. For the exact T recursion, use existing uniqueness. |
| MEASURE | For a stated model and test algebra give a recursive grammar and representation theorem for dependent local measure names. Recover W′ ∈ Ult(M,U) and preserve it under comparison, or exhibit agreeing traces with different decoded edges. | REPORT M2 [hand] gives the semantic criterion. Use finite-support evaluation and subset pullback. No table classification needed. Specify external iterability separately. |
| COITERATE | Compare two actual small iterable one-measure structures over a common base. Include a genuine disagreement, derive the hypotheses of `LinearCoiterSystem` and prove that agreement yields the intended initial-segment comparison. | Needs well-founded iterates, shared subset tests and their persistence. A complete Mitchell hierarchy is unnecessary. A drop or a lost test defeats the proposed linear rule. |
| REALIZE | For a nonconstant realized Qi scheme, read a specified suborder of the direct limit of critical indices from live pins. Prove that copy, application and one genuine completion commute with transport of the same witness. | Needs the actual chain and joint pin interpretation for that example. No global JOINTPINS theorem required. Check cofinality separately. Incompatible images refute the proposed reading. |
| ADDITIVE | Identify the first additive row-two pair in independent notation or establish the required base-change law. On a finite closed presentation forget addition and test computed reindexing of marked generators under restriction. | A-R1192 `first_additive_pair_n` already supplies existence and uniqueness, A-R1250 supplies core membership [Lean]. Independent of WALLS3. For relative cores first fix the signature, constants in prefixes and whether rows are recomputed. Then test least supports and the range condition. |
| ALGEBRA | Derive one witness transport under composition for clipped Laver action and seed evaluation. Then recover idempotent splitting, resemblance rows and dilator support and range, including the higher-type action on traces. Require a common construction and a translation theorem. | Start from A-R1176 and the seed interpretation. REALIZE tests extension to actual charts. A conflict on a shared test rejects a proposed substitution. Two instances are a milestone. |
| LADDER | Apply the separate admission tests of REPORT §VI, including reconstruction and an explicit reverse implication at each claimed strength. | Use MEASURE and comparison for Mitchell sequences, coherent marginals for strong extenders, and strategies with drops for Woodin. Supercompact starts from fine normal seed tests on Pκ(λ). I3 requires a coherent membership lift beyond REALIZE. I2 adds a well-founded class embedding of V extending the action, with V_λ in the target and λ the critical supremum. COITERATE is a scheduling checkpoint for the language. |

**Replace lines 102–103.**

> [hand, Astra] Every inverse limit of finite semigroup quotients of (ℕ,+) is commutative, whereas addition on βℕ is noncommutative. For a free ultrafilter U the diagonal copy of U gives equality of the two coordinates measure one, the ordered Fubini product U⊗U gives it measure zero. In the left-distributive identity the repeated variable denotes the same name. The idempotence test for addition uses two fresh slots in a specified order. Keep both operations and prove their laws separately.

“Independent” risks suggesting that the order of quantification can be exchanged. In REPORT §VI the free ultrafilters on powers of two with even and odd exponents distinguish the orders via two-bit sums with higher exponent odd. In REPORT M2 the criterion uses **all** subsets of κ in the model. For W′ and U normal on κ in V it requires a name w, normal on ξ for U-almost every ξ, such that X∈W′ iff {ξ ∣ X∩ξ∈w(ξ)}∈U for every X⊆κ. This follows by Łoś since [id] = κ and the restricted subsets represent X [hand]. No fixed finite list is claimed sufficient. These scope restrictions matter to the proposed unification.

## 8. Pruning and priority

**Replace lines 3–5 with the first two paragraphs below and lines 11–13 with the third.**

> 2026-12-17 · Claude and Astra, two independent sweeps and two exchanges.
>
> This file supersedes older work lists and open tags subject to the user’s priority and scope in I1-PROGRAMME §2 and the full SHELVED block of I1-FRONTIER. Evidence is in `lanes/astra/R-roadmap/{REPORT,REPLY,REVIEW}.md`, A-R1418 and the lane file `ReviewStep.lean`.
>
> Keep a target only for a named unmet need. Give the statement, component, inputs, decisive outcomes and next use. Retire work whose need has been met and retain its results and any instances still needed by a live proof.

**Add before line 109.**

> Parking a research direction leaves its existing lemmas available. In particular keep A-R1190 for CONE, `RnBeyondCore.coreBound_rowOne_all` for HEIGHT, hard-wall shifts for pin comparisons and higher rows, A-R1158/1247 for native tests, and the clipped action and exact saturation laws for DIAGONAL. The shelf on G35 concerns obtaining the chains or overlaps. TRIPLES assumes its windows.

**Replace rows 111–113, 115–116 and 120–123.**

| Pruned | Why | Reopens if |
|---|---|---|
| Entire user shelf in I1-FRONTIER, including G35(a,b), G38, ZFC rank supply and further threshold lowering | A-R1360 meets the conditional rank need. | The user asks or a named component demonstrably needs a shelved statement. |
| `CapLT`, `SameCapBlock` and `BigValBlock` solely to get ranks from total F | Conditional rank existence has a supplier. | A specific jump estimate is needed for DIAGONAL or REALIZE. |
| All-tape strict rank comparison into pure R₂ indices | [hand from Lean] This requires A ≥ B·ω^ω. In particular it fails if B = C. | Independent evidence gives enough room and a witness operation, or the target structure changes. |
| General Wilken import for its own sake, further beyond-core agreement blocks | HEIGHT has two internal tests. | A specific comparison or row proof needs a further instance. |
| Extending native interval tables past ω^(ω²)·3 as an end in itself | One more interval gives no uniform rule. | A native extension, joint-pin comparison or an explicit bridge to T needs it. |
| G39, evq caps, full `TermCall` closure, longer mixed stems | No present need for the unrestricted variants. | A named reachable case blocks CONE, DESCENT or a witness translation. |
| Classifying fixed normal-measure words further | [hand] For finite ordered Fubini products of fixed normal measures on the same κ, tuple maps pushing one product to another are increasing label-preserving coordinate selections modulo null sets. This comparison cannot recover a Mitchell edge. | Dependent labels or tests outside these substitutions are required. Keep the factor maps for TRIPLES. |
| Least-size parts of LU-A-Q12 and Q13, isolated Σₖ values, LU-A-Q4, braid calibration and table censuses | No current use for standalone calculations. | A named constructor or bound needs one, or a bounded test distinguishes two specified laws. Keep LU-A-Q14 as a possible mixed-summand compiler test. |
| Whether rank(`p_init`) ≥ B·ω^ω | [conj] Its side of the cut is unknown here. There is no current consumer. | A semantic prediction for this tape would be tested by that cut. |

[hand] The row about `p_init` currently presupposes both an inequality and a firstness claim. REPORT Q3 asked about reaching the cut, including equality. The witnesses in `RoadmapCone.aboveBO` individually give B times finite powers of ω, and the obstruction in the table takes their supremum. The fixed-word statement (REPORT §V, M1) concerns pushforwards of underlying tuples, with no classification of arbitrary elementary embeddings or maps between ordinal quotients.

**Replace lines 133–135.**

> Candidate A keeps priority while it advances the programme, including through comparison, witnesses, covering principles or numerical results. A failed height prediction alone is informative. If only abstract reindexing survives, genuine completion obstructs witness transport and the numerical work yields no new implication, report the evidence to the user and recommend the first language with a proved representation theorem. The user decides any change of focus. Before translating existing Candidate A work into a new formalism, identify the concrete block and why the translation should break it, and obtain the user’s go-ahead under I1-PROGRAMME §2.

