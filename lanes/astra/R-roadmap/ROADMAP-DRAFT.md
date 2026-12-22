# Roadmap to the full I-1 programme

2026-12-17 · Claude main thread (Fable 5.2) and Astra 6.3 high, from two independent sweeps and one exchange.
**This file decides what is worked on.** It overrides older `[open]` tags, priorities and lane lists elsewhere.
Evidence: `lanes/astra/R-roadmap/REPORT.md`, `REPLY.md`; new Lean results: `A-R1418`. Results by component: `I1-FRONTIER.md`.

Grades: [Lean] checked here · [source] read in a paper · [hand] argument not formalized · [conj] conjecture.

## Rule for targets

A target is listed only if a component needs it and nothing already supplies that need. "Open" is not a reason.
Anyone adding a target states: the claim, the component that needs it, what settles it either way, and what it unlocks.
When a target is settled, or its need is met another way, move it to **Pruned** in the same commit.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory.
Carlson proved four things for order two: which finite patterns occur, that each has a unique least copy, that the resulting
order is computable, and that it does not depend on the hierarchy chosen. The programme is complete at a level when these
four hold there, together with an independent measure of strength and a use in a proof. He named the next step himself:
structures "with embeddings which move ordinals" [source: Carlson 2001, §13].

| Stage | What it adds | State |
|---|---|---|
| 0. Pure order two (R₂) | control case, nothing moves | the four theorems are [Lean]; its height has no number in Lean yet |
| 1. One moved point | the canonical triple T | defined, two new laws found; recognition open |
| 2. Several moved points | rows of Qi's patterns (Candidate A) | well-founded from a hypothesis below the first ω-Erdős cardinal [Lean]; no core, no general comparison |
| 3. One normal measure, then Mitchell order | the first large-cardinal data a pattern must record | exact tests written down [hand]; nothing built |
| 4. Extenders, strong, Woodin, supercompact | coherent systems of measures, strategies | admission tests only (REPORT §VI) |
| 5. I3 and I2 | self-application, Laver tables | forward bridge F ⇒ f [Lean] |

What changed in our view:
1. **Candidate A is not pure R₂ under another name**, if the two expected heights are right. It has ranks B·ωⁿ above `p_BO` [Lean].
   The part *below* `p_BO` may still match R₂.
2. **The weakest assumption so far** was that larger ordinals mean stronger embeddings. The T-table of measure seeds is always
   full, so it cannot tell two measures apart [hand]. From stage 3 on, patterns must record more than order.
3. **A bare order isomorphism is not a result.** Any two long enough well-orders have one. A comparison counts when it comes with a
   computable translation, or an operation on witnesses that is proved to commute with it.

## Active targets

Claim one in `_Inbox/gemini/logic-unity/claims/` before starting, and release it when you stop.

### CONE — calibrate Qi's patterns below `p_BO`
- **Claim.** One law for the step from one gain floor to the next, uniform in the floor, in a fixed collapsing system. Then B = the order type of
  Carlson's Buchholz segment below D₀D_ω0.
- **Needed by** 6, 8, 10 and Track A: it is the only place where Qi's side and the resemblance side have a predicted common value.
- **Start from** `gain2_eq_psiS_svoOmega`, `BOCalibrationEndpoint.calibration_iff`, `RoadmapCone.cone_iff`.
- **First deliverable.** An upper bound for the floor step that does not mention a particular floor.
- **Settles.** A uniform bound opens the upper half. A term that escapes the proposed rule refutes that rule.
- **Not wanted.** Exact values of gain 3, 4, … one at a time.

### TRIPLES — which finite tables of T occur?
- **Claim.** Assuming arbitrarily long finite windows, the finite tables of (Ord; <, T) are exactly those closed under order, roof closure, fusion,
  `fixedPair` and `incoming`.
- **Needed by** 1, 3, 9: this is Carlson's first theorem at stage 1. Chains are a hypothesis, so this does not reopen G35.
- **First deliverable.** Are realizable tables on the same points closed under intersection? Prove it, or give two that are not.
- **Settles.** Intersection plus single omissions gives recognition. A failed intersection shows that no list of positive
  implications can work, and the calculus must name omissions.
- **Then.** Simultaneous least copies, comparison of marked points, the same for jointly moved points (stage 2). As the first
  interpretation, prove that seeds of an iterated measure form a T-clique, and find which extra test separates two measures.

### HEIGHT — give the core of R₂ its number
- **Claim.** C = W, with C = `coreBound` and W = `Wilken2021.oneInf stdΩ` (Wilken's 1^∞).
- **Needed by** 3, 6, 8. Every bound "below `coreBound`" is uncalibrated until then. This is the finish line for the Wilken import.
- **Method.** `RoadmapHeight.internal_test`: show **Rich** (row-two chains of every finite length below W) and **Stops** (cofinally many
  supported ≤₁-minimal points below W). Source for the split: Carlson–Wilken 2012, Thm 7.9(a,c), Cor. 7.11 and 7.14.
- **First deliverable.** Choose the two families, list exactly which repaired lemmas they use, and prove a native row claim on one.
- **Scope.** Finish only the lemmas those families need. The general evaluator, assignment 3.89 and Theorem 4.2 above W are not targets.
- **Kept separate.** W = O (translation to Buchholz's order) and A = C (end point of the index) are different statements.

### DIAGONAL — can Qi's f bound Laver's F? (short test)
- **Claim.** For some primitive recursive g, every separator search for F at r succeeds by g(max of f(P,r) over |P| ≤ r).
- **Needed by** 4, 10, 12. A yes gives totality of F from a hypothesis far below I3. Astra leans against it, about two to one, with low confidence.
- **First deliverable.** The one-step inequality in REPLY §3, or a compression of long tapes into the range excluded by `RoadmapDiagonal`.
- **Stop** when either direction yields a general implication or the test fails at its stated scope. No open-ended table computation.

## Queue

Independent of the four above, so free sessions can take them now.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| WEAKBASE | Prove in RCA₀ that "no infinite labelled unit-forest computation" is equivalent to well-ordering of the compressed epsilon order; then use one notation in an actual proof reduction for PA | 4, 8, 10 | the proof, or the first induction that RCA₀ lacks |
| WALLS3 | Formalize Astra's signed-wall lemma; decide whether first occurrences in pure R₃ need negative information | 1, 3, 6 | an exact table that appears earlier than any positive demand explains, or a proof that none does |
| COMPILER | A computable map from normalized unit notations below φ(2,0) to valid order-two codes with the right index | 3, 5, 6, 12 | the map with its witness operation; a wrong comparison refutes a candidate |
| DOUBLETREE | Calibrate positive order-two covering over ACA₀ through Carlson's double trees (lower half is a short [hand] reduction) | 5, 8, 10 | the matching upper reduction, or a separating model |

## Later, with what they wait for

| Name | Target | Waits for |
|---|---|---|
| JOINTPINS | Recognition and least copies for rows with several moved points | TRIPLES |
| DESCENT | Computable comparison and step bounds on the cone | CONE or COMPILER |
| MEASURE | Pattern tests that see "W belongs to the ultrapower by U" (exact criterion in REPORT §V, M2) | seed part of TRIPLES |
| COITERATE | Build a real comparison of two one-measure structures, as an instance of `LinearCoiterSystem` | MEASURE |
| REALIZE | One actual embedding process whose direct limit is read off from a Qi pattern, through one genuine completion | JOINTPINS |
| ADDITIVE | The same patterns over ordinals with addition; first additive row-two pair; relative cores as functors | WALLS3; signature to be fixed first |
| ALGEBRA | Track A: one transport theorem with two genuinely different instances (Laver action and measure seeds first) | REALIZE or MEASURE |
| LADDER | Extenders, Woodin, supercompact, I3/I2, each with its own admission test (REPORT §VI) | COITERATE |

Constraints on ALGEBRA [hand, Astra]: finite semigroup quotients cannot recover the addition on βℕ, and self-distributivity needs the *same*
witness twice while idempotent splitting needs two *independent* ones. A common definition must keep these apart.

## Pruned

Results stay valid. Reopen only under the stated condition.

| Pruned | Why | Reopens if |
|---|---|---|
| ZFC rank existence, G35(a,b), G38, weaker hypotheses for rank existence (**user decision**) | need met by A-R1360 | the user asks, or a component is shown to need it |
| Total F ⇒ rank existence, `CapLT`, `SameCapBlock`, `BigValBlock` | it was a route to ranks, which we have | REALIZE or DIAGONAL needs a specific jump estimate |
| Identifying all of Qi's ranks with R₂ indices | contradicts B·ωⁿ if the expected heights hold | a larger target structure is proposed |
| More gain-2 bounds; gain n case by case | gain 2 is exact | a case tests a uniform step for CONE |
| Wilken import as an end in itself; R₂ and R₃ agreement beyond the core, next ω-power | no consumer | HEIGHT or WALLS3 uses the lemma |
| Further native wave intervals (3C and beyond) | one more interval gives no general rule | it refutes a rule from TRIPLES |
| Isolated landmarks and families: V/W/B, σ, ν, Q₂, P₃, G₀, "complete quotients" | values known or without use | a compiler needs an effective representative |
| Plain-call bounds just above Γ₀; standalone Hardy and Goodstein milestones | no reversal attached | WEAKBASE consumes one |
| Formalizing Carlson and Wilken papers without a consumer | effort without a target | a listed target names the lemma |
| Spacer padding (G39), evq caps, full `TermCall` closure, mixed stems | tools for routes now closed | a proof in CONE meets an unhandled case |
| Words of fixed normal measures as a calculus | such maps are only selections of positions [hand] | dependent labels are added (MEASURE) |
| Least sizes of patterns of given rank (LU-A-Q12, Q13); LU-A-Q4; braid calibration; small-table censuses | no component uses them | a finite table separates two stated laws |
| First named pattern above B·ω^ω (`p_init`) | no consumer yet | REALIZE predicts something about it |

## Where Claude and Astra still differ

- **How much T means.** Claude sees (Ord; <, T) as the first moving analogue of Carlson's R₁. Astra calls it the first moving *test language*: its
  finite responses do not assemble into one embedding, and it cannot see measures. TRIPLES tests this either way.
- **Starting on measures.** Claude would begin the seed part of TRIPLES at once, since stages 3 to 5 are empty. Astra would wait for the table results.

## When to change course

Candidate A keeps its priority while CONE or JOINTPINS advances. If the cone admits only abstract reindexing, transport fails at a
genuine completion, and DIAGONAL gives nothing beyond the known upper proof, then Candidate A becomes a source of examples,
and the main effort moves to the first language with a proved representation theorem. That decision is the user's.
