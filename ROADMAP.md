# Roadmap to the full I-1 programme

2026-12-17 · Claude main thread (Fable 5.2) and Astra 6.3 high: two independent sweeps and two exchanges.

Updated the same day, 16:05 CST, after the first rounds on these targets (A-R1447–A-R1485).

**This file decides what is worked on.** It replaces older work lists and `[open]` tags. The user's priority and scope
(`I1-PROGRAMME.md` §2 and "Priority") and the SHELVED block of `I1-FRONTIER.md` stand above it.
Full arguments: `lanes/astra/R-roadmap/{REPORT,REPLY,REVIEW}.md`. New Lean results: `A-R1418`. State by component: `I1-FRONTIER.md`.

Grades: [Lean] checked here · [source] read in a paper · [hand] argument, not formalized · [conj] conjecture.

## Rule for targets

Keep a target only for a named need that nothing already meets. "Open" is not a reason.
To add one, state the claim, the component that needs it, what settles it either way, and what uses the result.
When a need is met, move the target to **Pruned** in the same commit, and keep its results.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory.
Carlson's order-two benchmark has four parts: which finite patterns occur, unique pointwise-least copies, a computable comparison of
names, and agreement between different hierarchies on the patterns they share [source: Carlson 2009, Thms 14.10–11; 2011,
Categoricity Theorem and Cor. 0.8]. He named the next step: structures "with embeddings which move ordinals" [source: 2001, §13].

A level counts as finished when it has a recursive finite calculus, those four results with explicit hypotheses, a theorem saying which
embeddings the patterns recover, comparison under iteration where that applies, strength bounds from both sides, and a use in an actual
proof. Track A also needs one construction that yields its four families and carries a theorem between them.

| Stage | What it tests | State |
|---|---|---|
| 0. Pure R₂ | nothing moves; control case | the four **pure** results are [Lean]. Its height has no independent number yet |
| 1. One moved point | the triple `RecursiveTriples.T`: every finite positive test has a response sending b to a | [Lean] recursion, uniqueness on a well-order, the known laws, recognition on four points. Larger tables open |
| 2. Several points at once; Candidate A | joint pins, and what they mean on Qi's rows | ranks exist under finite long charts, a hypothesis met below the first ω-Erdős cardinal if there is one [Lean]. Local solver up to ω^(ω²)·3 [Lean]. Global least copies and comparison open |
| 3. One normal measure, Mitchell order | which data beyond order a pattern must record | criteria [hand]; abstract comparison and reconstruction results [Lean]; nothing on actual iterates |
| 4. Strong, Woodin, supercompact | coherent extenders and strategies, or fine normal measures | admission tests only (REPORT §VI) |
| 5. I3 and I2 | embeddings of rank fragments | total Laver F implies total Qi f [Lean]. No reconstruction |

The stages organize work. They are not a claimed chain of implications or of consistency strengths.

**What the sweep changed.** B is the rank of `p_BO`, C is `coreBound`, A is `canonicalAnswer 2` (A ≤ C [Lean]),
W is `Wilken2021.oneInf stdΩ`, and O is the order type of Carlson's Buchholz segment below D₀D_ω0.
1. Valid stable tapes have every rank B·ωⁿ [Lean]. So if B ≥ C, no reading of all Qi tapes into pure R₂ can preserve strict rank
   comparison [hand]. The tapes below `p_BO` have exactly the ranks below B [Lean], and that cone is the right thing to compare.
2. Larger ordinals need not mean stronger embeddings. The T-table on the bare seeds of an iterated normal measure is the full one,
   whatever the measure [Lean, A-R1450, A-R1453]. From stage 3 on, patterns must record more than order.
3. Equal order types give an abstract isomorphism and no more. A comparison counts here when it is a computable translation that
   preserves and reflects order, or comes with an operation on witnesses proved to commute with it.

## Active targets

Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop.

### CONE: calibrate Qi's patterns below `p_BO`
- **Claim [conj].** B = O. By `BOCalibrationEndpoint.calibration_iff` this means every gain(2^(m+1)) is at most O, and every term of the segment lies
  below some such gain.
- **Needed by** 6, 8, 10 and Track A. It is where Qi's side and the resemblance side have a predicted common value.
- **Done [Lean].** Gain 2 is placed among the two-cardinal collapses (A-R1454). B ≥ gain 2 · ω^(ω³), by a recurrence that stops exactly
  there (A-R1469), so multiplying by a fixed factor per floor cannot reach O.
- **Next deliverable.** The law for the extra donor pair that `BOGainLimit.compact (n+1)` adds: an interpretation that takes that pair uniformly in n and bounds
  every descendant under both E and M. The gain-2 evaluator changes its level inside one floor and does not cross floors.
- **Settles.** A gain above O, or one term above all gains, refutes the equality. A failed rule refutes only that rule.
- **Not wanted.** Exact values of gain 3, 4, … one at a time; better constants in the recurrence.

### TRIPLES: which finite tables of T occur?
- **Claim [conj].** Assume arbitrarily long finite increasing lists with T on consecutive triples. On a fixed finite order the tables that occur are
  exactly those closed under downward roofs, `fuse_at_roof`, `fixedPair` and `incoming`. Necessity is [Lean].
- **Needed by** 1, 3 and later 9. The lists are a hypothesis, so this does not reopen G35.
- **Done [Lean].** True on four points (A-R1484). In general it is equivalent to closure under intersection plus single omissions (A-R1463).
- **Next deliverable: one start.** Tables whose triples all start at the first point a. The laws then impose only `top_down`, so for a < b₁ < … < b_m
  *every* choice of highest roofs for the pairs (a, b_j) should occur. Prove it, or find a choice that cannot occur: that is a fifth law.
  Start with crossing roofs on five points: T(a,b,d), T(a,c,e), ¬T(a,b,e) for b < c < d < e. Known constraints are in A-R1484.
- **Method that worked.** Take the least point with a richness property; no smaller point can then start a triple across it. It gives highest roofs just
  after the middle. Wider roofs need more than the least point.
- **Not wanted.** More exact values of T on ordinal intervals, and five-point tables one by one, unless a case tests one of the two statements above.
- **Then.** Simultaneous least copies, whether they realize the closed table exactly, and comparison of marked names.

### HEIGHT: give the core of R₂ its number
- **Claim.** C = W. **Needed by** 3, 6, 8: every bound "below `coreBound`" is uncalibrated until then.
- **Test.** `RoadmapHeight.internal_test` [Lean]: C = W iff **Rich** (increasing row-two chains of every finite length below W) and
  **Stops** (every x < W has some y with x < y < W and not x ≤₁ y). ≤₁-minimal points cofinal in W suffice for Stops.
- **Done [Lean].** Criteria for both halves (A-R1451). Wilken's first collapses computed up to the small Veblen ordinal (A-R1461, A-R1466, A-R1477).
  That side now matches what was already known about C (A-R1101), so it gives no new bound on C.
- **Next deliverable.** A claim about R₂ itself that is uniform in the level n: either cofinal ≤₁-minimal points below `thetaSup stdΩ n 0` for all n, or
  a row-two chain of length n below some level. Source for the split: Carlson–Wilken 2012, Thm 7.9(a,c), Cor. 7.11 and the proof of Cor. 7.14.
  A-R1485 shows a way to get open walls with no bound on the level.
- **Not wanted.** The next single collapse (the large Veblen ordinal, and so on) without such a claim.
- **Scope.** This replaces the general Wilken import. Finish the instances those families need, and stop at C = W.

### WEAKBASE: what termination of the unit fragment proves
- **Target.** In RCA₀: no infinite labelled unit-forest path iff no infinite `NoteLess`-descent on `admissibleC`; and the latter follows from termination
  of literal raw paths. **Needed by** 4, 8, 10.
- **Done [Lean].** The whole chain of implications, and every sequence it builds is primitive recursive in the given path (A-R1455).
- **Next deliverable.** Make that chain a derivation in RCA₀. First remove the ordinals from the proofs of the four helper lemmas
  (`ready_literal_reply`, `arithmetic_edge`, `packet_call`, `oracle_packet`), then state each induction with its formula.
- **Settles.** The derivation, or a separating model. An induction missing from one proof does not separate them.

## Queue

The first steps need none of the four results above, so free sessions can take them now.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| PA-USE | A proof transformation over PRA from a supposed PA contradiction to a controlled descent in the ε₀ part of these codes, with the actual comparator. Infrastructure is [Lean] (A-R1459). The usual cut commutations raise that measure (A-R1471), so use a natural-sum measure or reductions that avoid them | 10 | the transformation, or a cut step that fails to descend |
| WALLS3 | `HardWallConverseN 3`: below `coreBoundN 3`, is every hard wall the canonical value of a code? The signed and positive forms are now equivalent to this [Lean, A-R1448, A-R1470], and a counterexample can only lie above the first proper row-three target | 1, 3, 6, 9 | a proof, or a signed table whose first occurrence no positive demand explains |
| COMPILER | An exact order-two code for ε_β, uniformly in normalized β, below φ(2,0). Sums, ω-powers and comparison are finished, and so is everything below ε_(ω^ω+1) [Lean, A-R1474–A-R1483]; A-R1483 proves that the ε-atoms are all that is missing | 3, 5, 6, 12 | a verified supplier of atoms, or an obstruction to effective selection. Not one ε after another |
| DOUBLETREE | Transfer Carlson's covering principle to diagrams taken from actual Qi computations. The direct reading (copy ancestry and pin images on the same points) breaks three of the double-forest laws [Lean, A-R1458]. So either name a fragment where copies have unit width and show that it is closed under computation, or give derived points on which the laws hold | 5, 8, 10 | each direction on its own. The pure order-two case has a [hand] proof in REVIEW §2 and is a control, not a discovery target |
| MEASURE | Names for measures that depend on lower points, enough to recover "W′ belongs to the ultrapower by U", relative to a model (criterion: REPORT §V, M2). The finite-support ultrapower and its Łoś theorem for T are [Lean] (A-R1450, A-R1453). One fixed subset separates two measures, so fixed subsets are not the test: use families indexed by lower seeds | 3, 7 | finite names that decide the Mitchell order between two given measures and are kept by the finite responders, or a pair they cannot decide |

## Later

| Name | Target | Inputs |
|---|---|---|
| JOINTPINS | One response per test that moves all designated points at once; compare with Qi's rows; recognition and least copies | one-point semantics; guided by TRIPLES, not blocked by it |
| HEIGHT COMPARISONS | W = O, and separately A = C. B = O, W = O and C = W give the pointed match with Qi; A = C adds the unmarked one | independent of each other |
| DESCENT | Decide rank comparison on cone paths, and bound a strict step by a computable index. Neutral calls counted separately | a chosen notation; the unit fragment is the first test |
| INVARIANCE | Compare the systems of least marked names between hierarchies satisfying weaker stated axioms | names from TRIPLES or JOINTPINS |
| MEASURE, second step | A recursive grammar for those names | the queue entry MEASURE |
| COITERATE | Compare two actual small iterable one-measure structures, with a real disagreement; derive the hypotheses of `LinearCoiterSystem` | iterates, shared subset tests and their persistence |
| REALIZE | One actual embedding process whose direct limit is read from a Qi pattern, with copy, application and one genuine completion commuting | the joint-pin reading of that one example |
| ADDITIVE | Name the first additive row-two pair; test what forgetting addition does to least copies; then relative cores as functors | signature and treatment of constants fixed first |
| ALGEBRA | Track A: one theorem carrying a witness along a composition, in two different instances (Laver action, measure seeds). Then the other families | A-R1176 and the seed part of TRIPLES |
| LADDER | Extenders, Woodin, supercompact, I3 and I2, each with its own admission test | MEASURE and COITERATE as checkpoints for the language |

Constraints on ALGEBRA [hand, Astra]. βℕ's addition is noncommutative, so no inverse limit of finite semigroup quotients of (ℕ,+) recovers it.
In the left-distributive law a repeated variable is the *same* witness; the idempotence test uses two *fresh, ordered* ones. Keep both operations.

## Pruned

Results stay available. In particular keep A-R1190 for CONE, the hard-wall shifts, `RnBeyondCore.coreBound_rowOne_all` for HEIGHT, the native
solver for JOINTPINS, and the clipped-action laws for DIAGONAL.

| Pruned | Why | Reopens if |
|---|---|---|
| The whole SHELVED block: ZFC rank existence, G35(a,b), G38, weaker hypotheses for ranks (**user decision**) | need met by A-R1360 | the user asks, or a named component is shown to need it |
| DIAGONAL (does f bound Laver's F?) | one round, undecided: the step test is exactly a lower bound on a Laver-table period (A-R1449). Its own rule then gives the slot to WEAKBASE | someone has a concrete g and a lower bound on D(r) |
| More realizations of T on ordinal intervals; more normal-measure seed cliques | classification below ω^ω and the clique are done | a case tests the one-start statement |
| Total F ⇒ rank existence, `CapLT`, `SameCapBlock`, `BigValBlock` | a route to ranks, which we have | DIAGONAL or REALIZE needs a specific jump estimate |
| Strict comparison of **all** Qi tapes with R₂ indices | needs A ≥ B·ω^ω; fails if B = C | independent evidence of enough room, or another target structure |
| More gain-2 bounds; gain n one at a time | gain 2 is exact | a case tests the uniform step |
| The Wilken import for its own sake; more agreement blocks beyond the core | HEIGHT has two internal tests | a specific proof needs an instance |
| Native wave tables past ω^(ω²)·3 for their own sake | one more interval gives no rule | JOINTPINS or a bridge to T needs it |
| Isolated landmarks and families: V/W/B, σ, ν, Q₂, P₃, G₀, "complete quotients" | values known or unused | a compiler needs an effective representative |
| Plain-call bounds just above Γ₀; standalone Hardy and Goodstein milestones | no reversal attached | WEAKBASE or PA-USE consumes one |
| Formalizing Carlson and Wilken papers without a consumer | no need named | a listed target names the lemma |
| Spacer padding (G39), evq caps, full `TermCall` closure, mixed stems | no present use | a reachable case blocks CONE or DESCENT |
| Shortening a maximizing tape into the range of `RoadmapDiagonal.advance` | impossible: every maximizer has length exactly r (`RoadmapStep.short`, `advance_excluded`) | a different resource comparison |
| Further classification of words of fixed normal measures | such maps only select positions [hand] | dependent labels are added |
| Least sizes (LU-A-Q12, Q13), LU-A-Q4, braid calibration, small-table censuses | no current use | a bounded test separates two stated laws. LU-A-Q14 stays as a possible test for COMPILER |
| Whether rank(`p_init`) ≥ B·ω^ω | unknown, and nothing uses it yet | REALIZE predicts something about that tape |

## Where Claude and Astra still differ

- **How much T means.** Claude sees the first moving analogue of Carlson's R₁. Astra calls it the first moving *test language*: the finite
  responses send b down to a and cannot form one increasing map on the whole segment, though elementary maps going up can justify them.
  Recognition alone will not settle this.
- **Measures.** Astra wanted a concrete test of transport or reconstruction before opening a separate lane. The seed test is now done in Lean, so
  Claude has put MEASURE in the queue with such a test: dependent names that decide the Mitchell order. Astra has not been asked about this change.

## When to change course

Candidate A keeps its priority while it advances the programme, through comparison, witnesses, covering principles or numerical results.
A failed height prediction is informative and no reason to leave. If only abstract reindexing survives, a genuine completion blocks the transport
of witnesses, and the numerical work gives no new implication, we report that to the user and recommend the first language that has a
proved representation theorem. The user decides.
