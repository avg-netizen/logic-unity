# Roadmap to the full I-1 programme

2026-12-17 · Claude main thread (Fable 5.2) and Astra 6.3 high: two independent sweeps and two exchanges.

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
| 1. One moved point | the triple `RecursiveTriples.T`: every finite positive test has a response sending b to a | [Lean] recursion, uniqueness on a well-order, the known laws. Recognition open |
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
   whatever the measure [hand]. From stage 3 on, patterns must record more than order.
3. Equal order types give an abstract isomorphism and no more. A comparison counts here when it is a computable translation that
   preserves and reflects order, or comes with an operation on witnesses proved to commute with it.

## Active targets

Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop.

### CONE: calibrate Qi's patterns below `p_BO`
- **Claim [conj].** B = O. By `BOCalibrationEndpoint.calibration_iff` this means every gain(2^(m+1)) is at most O, and every term of the segment lies
  below some such gain.
- **Needed by** 6, 8, 10 and Track A. It is where Qi's side and the resemblance side have a predicted common value.
- **First deliverable.** One rule, uniform in the floor, that takes a bound and witness for a floor to a bound and witness for the next, with a
  base case. Translate the collapse in `gain2_eq_psiS_svoOmega` into the chosen notation before calling it a Buchholz term.
- **Settles.** A gain above O, or one term above all gains, refutes the equality. A failed rule refutes only that rule.
- **Not wanted.** Exact values of gain 3, 4, … one at a time.

### TRIPLES: which finite tables of T occur?
- **Claim [conj].** Assume arbitrarily long finite increasing lists with T on consecutive triples. On a fixed finite order the tables that occur are
  exactly those closed under downward roofs, `fuse_at_roof`, `fixedPair` and `incoming`. Necessity is [Lean].
- **Needed by** 1, 3 and later 9. The lists are a hypothesis, so this does not reopen G35.
- **First deliverable.** Are the tables that occur on the same positions closed under intersection? Prove it or give two that are not. Alongside:
  can each triple outside the closure of a demand be omitted on its own?
- **Settles [hand].** The two together are equivalent to the claim. A failed omission gives a new law. A failed intersection shows that no
  list of positive implications suffices.
- **Can start at once, beside it.** Show that seeds of an iterated normal measure form a T-clique, and find which named subset tests a finite
  presentation needs to separate two measures.
- **Then.** Simultaneous least copies, whether they realize the closed table exactly, and comparison of marked names.

### HEIGHT: give the core of R₂ its number
- **Claim.** C = W. **Needed by** 3, 6, 8: every bound "below `coreBound`" is uncalibrated until then.
- **Test.** `RoadmapHeight.internal_test` [Lean]: C = W iff **Rich** (increasing row-two chains of every finite length below W) and
  **Stops** (every x < W has some y with x < y < W and not x ≤₁ y). ≤₁-minimal points cofinal in W suffice for Stops.
- **First deliverable.** Choose the two witness families, list the repaired Wilken lemmas they use, and prove a native row claim on one.
  Source for the split: Carlson–Wilken 2012, Thm 7.9(a,c), Cor. 7.11 and the proof of Cor. 7.14.
- **Scope.** This replaces the general Wilken import. Finish the instances those families need, and stop at C = W.

### DIAGONAL: can Qi's f bound Laver's F? (short test)
- **Question [conj], needed by** 4, 8, 10, 12. Is there one primitive recursive g such that for every r ≥ 2, if all valid tapes of length ≤ r
  succeed at input r with maximum output D(r), then g(D(r)) is a separating level for F at r? The proof may not assume that F is total.
- **Payoff [hand from Lean].** Yes would give totality of F from a hypothesis met below the first ω-Erdős cardinal.
- **First deliverable.** Fix a monotone g, put b(r) = g(D(r)), and test the base case and the step `actN (b(r+1)) gen (b(r)−1) < b(r+1)`.
  Together they suffice (`RoadmapStep.sufficient`).
- **Scope of a failure.** A failed step rejects this test only. A complete batch that still fails to separate rejects that g.
  Astra leans against a positive answer, with low confidence.
- **Stop** after a general implication, a failed test, or one round with neither. Then the slot goes to WEAKBASE.

## Queue

The first steps need none of the four results above, so free sessions can take them now.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| WEAKBASE | In RCA₀: no infinite labelled unit-forest path iff no infinite `NoteLess`-descent on `admissibleC`; and the latter follows from termination of literal raw paths. Use the emitter of A-R1201–1202. Audit the local arithmetic first | 4, 8, 10 | derivations in the base theory, or a separating model. An induction missing from one proof does not separate them |
| PA-USE | A proof transformation over PRA from a supposed PA contradiction to a controlled descent in the ε₀ part of these codes, with the actual comparator | 10 | the transformation, or a cut step that fails to descend |
| WALLS3 | Formalize Astra's signed-wall lemma [hand]. Then: below `coreBoundN 3`, is the least last point of every finite diagram also the least last point of some positive demand? | 1, 3, 6, 9 | a proof, or a signed table whose first occurrence no positive demand explains |
| COMPILER | For each normalized unit notation t below φ(2,0), compute a valid order-two code whose least top has index t, with serial addition on witnesses | 3, 5, 6, 12 | a verified compiler, or an obstruction to effective selection. A wrong comparison rejects one construction |
| DOUBLETREE | Transfer Carlson's covering principle to diagrams taken from actual Qi computations: copy ancestry and images of pins. Prove the double-forest laws or find a transition that breaks them; then the two reductions separately | 5, 8, 10 | each direction on its own. The pure order-two case has a [hand] proof in REVIEW §2 and is a control, not a discovery target |

## Later

| Name | Target | Inputs |
|---|---|---|
| JOINTPINS | One response per test that moves all designated points at once; compare with Qi's rows; recognition and least copies | one-point semantics; guided by TRIPLES, not blocked by it |
| HEIGHT COMPARISONS | W = O, and separately A = C. B = O, W = O and C = W give the pointed match with Qi; A = C adds the unmarked one | independent of each other |
| DESCENT | Decide rank comparison on cone paths, and bound a strict step by a computable index. Neutral calls counted separately | a chosen notation; the unit fragment is the first test |
| INVARIANCE | Compare the systems of least marked names between hierarchies satisfying weaker stated axioms | names from TRIPLES or JOINTPINS |
| MEASURE | A recursive grammar for dependent measure names that recovers "W′ belongs to the ultrapower by U", relative to a model (criterion: REPORT §V, M2) | finite-support evaluation; no table theorem needed |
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
- **Measures.** Both would start the seed test now, inside TRIPLES. Astra puts the main effort on intersection and omissions, and would open a
  separate measure lane only with a concrete test of transport or reconstruction. Claude would open it sooner, since stages 3 to 5 are empty.

## When to change course

Candidate A keeps its priority while it advances the programme, through comparison, witnesses, covering principles or numerical results.
A failed height prediction is informative and no reason to leave. If only abstract reindexing survives, a genuine completion blocks the transport
of witnesses, and the numerical work gives no new implication, we report that to the user and recommend the first language that has a
proved representation theorem. The user decides.
