# Roadmap to the full I-1 programme

2026-12-17 · Claude main thread (Fable 5.2) and Astra 6.3 high: two independent sweeps and two exchanges.

Updated the same day, 18:03 CST, after the first rounds on these targets (A-R1447–A-R1518).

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
| 1. One moved point | the triple `RecursiveTriples.T`: every finite positive test has a response sending b to a | [Lean] recursion, uniqueness, the positive laws, recognition on four points. No list of positive laws suffices from seven points on |
| 2. Several points at once; Candidate A | joint pins, and what they mean on Qi's rows | [Lean] one relation E for ≤₁, the triple and Qi's rows, with composition; the number of points moved is a strict hierarchy; E certifies every valid clean pattern under finite charts. Ranks exist under finite long charts, a hypothesis met below the first ω-Erdős cardinal if there is one [Lean]. Least copies and comparison open. The system with completion has Łoś's theorem on the iterated ultrapower, end-extension invariance, countable copies, and a least core point C_I in ZFC, countable, with every rank below it under a normal measure (A-R1525, A-R1526, A-R1548–A-R1550) |
| 3. One normal measure, Mitchell order | which data beyond order a pattern must record | criteria [hand]; abstract comparison and reconstruction results [Lean]. On actual iterates [Lean]: iterations along any well-ordered index set with a measure per index (A-R1560); order and facts do not separate two measures, two measurable points, or tuples of them (A-R1560–A-R1562), so first-order data at the named points is not enough; the length of the ultrapower is strictly monotone in the Mitchell order (A-R1563) |
| 4. Strong, Woodin, supercompact | coherent extenders and strategies, or fine normal measures | admission tests only (REPORT §VI) |
| 5. I3 and I2 | embeddings of rank fragments | total Laver F implies total Qi f [Lean]. No reconstruction |

The stages organize work. They are not a claimed chain of implications or of consistency strengths.

**What the sweep changed.** B is the rank of `p_BO`, C is `coreBound`, A is `canonicalAnswer 2` (A ≤ C [Lean]),
W is `Wilken2021.oneInf stdΩ`, and O is the order type of Carlson's Buchholz segment below D₀D_ω0.
1. Valid stable tapes have every rank B·ωⁿ [Lean]. So if B ≥ C, no reading of all Qi tapes into pure R₂ can preserve strict rank
   comparison [hand]. The tapes below `p_BO` have exactly the ranks below B [Lean], and that cone is the right thing to compare.
2. Larger ordinals need not mean stronger embeddings. The T-table on the bare seeds of an iterated normal measure is the full one,
   whatever the measure [Lean, A-R1450, A-R1453]. From stage 3 on, patterns must record more than order.
   The same holds for the system with completion at full first-order strength: increasing tuples of seeds satisfy the same formulas over order and
   facts [Lean, A-R1557].
   Different measures do not help: for normal measures A₀…Aₙ₋₁ and B₀…Bₙ₋₁ every such formula, with parameters, holds A-almost everywhere
   exactly when it holds B-almost everywhere, so two normal measures contain the same definable sets and seeds taken at different measures
   satisfy the same formulas [Lean, A-R1560]. Different measurable points do not help either: measured well-orders form an elementary chain
   and satisfy the same sentences [Lean, A-R1561], and increasing tuples of measurable points of a measured order satisfy the same formulas over
   parameters below them [Lean, A-R1562]. This is a limit of first-order formulas, not of order: if W ◁ U the ultrapower by W is strictly
   shorter than the ultrapower by U [Lean, A-R1563]. A stage-3 language must record data that is not first-order over order and facts at the
   points named, such as the position of the next seed or the lifted subset predicates of A-R1453.
3. Equal order types give an abstract isomorphism and no more. A comparison counts here when it is a computable translation that
   preserves and reflects order, or comes with an operation on witnesses proved to commute with it.

## Active targets

Claim in `_Inbox/gemini/logic-unity/claims/` before starting. Release the claim when you stop.

### CONE: calibrate Qi's patterns below `p_BO`
- **Claim [conj].** B = O. By `BOCalibrationEndpoint.calibration_iff` this means every gain(2^(m+1)) is at most O, and every term of the segment lies
  below some such gain.
- **Needed by** 6, 8, 10 and Track A. It is where Qi's side and the resemblance side have a predicted common value.
- **Done [Lean].** Gain 2 placed among the two-cardinal collapses (A-R1454). B ≥ gain 2 · ω^(ω³), by a recurrence that stops there (A-R1469). The opening of every compact
  floor (A-R1506) and one grammar of scoped requests for all their descendants (A-R1507). The exact gain-2 evaluator is ported to that grammar, with a first clause for a
  non-empty list under a copy head (A-R1516). A valuation that reads the copy at one point is too small: over all floors it stays below gain 2 (A-R1515). Positive pending
  donors raise the type of the operator transfinitely, with a lower bound for gain(n+2) above every finite closed type (A-R1518).
  The reference O is now a checked well-order: Carlson's own term cut below D₀D_ω0, with `calibration_cut_iff` reducing B = O to mutual cofinal domination (A-R1524).
  Exact local replay for a unit over a singleton pending forest, and a checked case where reusing the tree read at the starting owner gives the wrong result (A-R1522).
- **Exact value [Lean, A-R1551, A-R1552].** The clause for a unit with a non-empty pending forest under the active copy holds for every donor count and frame stack.
  With it, gain(n+1) = ω^(ω^h) for the height h of the compact tree of floor n+1, and the rank of `p_BO` is `mass Bheight`, where Bheight is the supremum of the dialogue
  heights of the fundamental floors.
- **Next deliverable.** Compare Bheight with O. O is an epsilon number, so **B = O is exactly Bheight = O** [Lean, A-R1554]. Wanted: the two cofinality directions
  between the heights of the compact trees and the levels D₀D_(n+1)0 (levels calibrated in A-R1535, A-R1539, A-R1542). Unclaimed.
- **Settles.** A gain above O, or one term above all gains, refutes the equality. A failed rule refutes only that rule.
- **Not wanted.** Exact values of gain 3, 4, … one at a time; better constants in the recurrence.

### JOINTPINS: the language of Qi's rows
- **Done [Lean], for every width.** The relation E(x;y), its laws, a strict hierarchy in the number of points moved at once, certificates for every valid clean pattern (A-R1488).
  E is the same in every uncountable well-order (A-R1502). Łoś's theorem holds for it on the iterated ultrapower of a normal measure, whose seeds carry every comparable row
  (A-R1511); so if a normal measure exists anywhere, such a sequence exists in the countable ordinals (A-R1513). Least copies exist for one shift row, for fans, and for both
  answers of the signed disjunction (A-R1508, A-R1517).
- **The limit of the positive picture.** Earlier starts at a pin are ordered by strength (A-R1501), so tables of E have no list of positive laws, and E cannot answer Qi's
  completion (A-R1504). It is the language of the clean patterns only; completion needs the image systems of A-R1009 and A-R1329.
- **A core.** A core point reaches every later point. Every finite configuration and every certificate occurs below each core point, core points have measure one, and the
  least one, C_E, is unchanged by the ultrapower (A-R1514).
- **Needed by** 1, 3, 5, 6 and Track A.
- **Located [Lean, A-R1520].** C_E exists in ZFC in every well-order in which countable sets are bounded, is countable, and is the same ordinal in all of them.
  It is the closure, in ω stages, under least tops of finite positive demands with parameters below; stage one is the supremum of least tops without parameters.
  Every certified valid clean pattern has raw rank below C_E.
- **Since then [Lean, A-R1534–A-R1545].** Non-core points have a greatest reachable point; ε₀ ≤ C_E in ZFC; under a normal measure φ(2,0) ≤ sup of clean ranks ≤ C_E;
  least copies exist for width-zero demands and at the boundary pins of shift demands.
- **Next deliverable.** (1) Does the closure stop at stage one, that is, is C_E the supremum of least tops of demands without parameters? (2) Is C_E the supremum of
  the ranks of valid clean patterns, or larger?
- **Settles.** (1) makes C_E computable from names. A demand with no least copy below C_E, or a gap between the supremum and C_E, shows what else the core contains.
- **Not wanted.** Occurrence tables for E; more positive laws.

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

## Queue

The first steps need none of the four results above, so free sessions can take them now.

| Name | Target | Needed by | Settled by |
|---|---|---|---|
| WALLS3 | `HardWallConverseN 3`: below `coreBoundN 3`, is every hard wall the canonical value of a code? Equivalent forms are [Lean] (A-R1448, A-R1470). A least counterexample lies above T·ω^ω, T the first proper row-three target, has a hard-wall remainder (A-R1530, A-R1546), and the question is reduced to downward closure and cofinality of the level-3 isominimal core (A-R1528) | 1, 3, 6, 9 | a proof, or a signed table whose first occurrence no positive demand explains |
| COMPILER | An exact order-two code for ε_β, uniformly in normalized β, below φ(2,0). Done below ε_(ω^(ω+1)) [Lean, A-R1498]. The operations so far raise the index by ω^k for each k and by ω^ω. Wanted: one operation that takes the size of the jump as input | 3, 5, 6, 12 | that operation, or an obstruction to effective selection. Not one endpoint after another |
| DOUBLETREE | Derived points on which copy ancestry satisfies Carlson's laws, and WQO for them, are [Lean] (A-R1500). But coverings that read only the copy history and the shapes of rows do not bound ranks: two real computations have identical histories and ranks ω^k + 2^m against at least ω^ω (A-R1510). Tags with live parent addresses are [Lean] on ordinary tapes: an increasing injection that keeps positive live-parent ancestry cannot lower the rank, and the version synchronized with the copy-history cover excludes the A-R1510 pair (A-R1523). Wanted: WQO for the synchronized relation, and the general request grammar | 5, 8, 10 | such tags with a rank statement, or the same kind of counterexample for them |

## Later

| Name | Target | Inputs |
|---|---|---|
| HEIGHT COMPARISONS | W = O, and separately A = C. B = O, W = O and C = W give the pointed match with Qi; A = C adds the unmarked one. A = C is reduced, not proved (A-R1519): it holds iff the wall of every epsilon index below A is below A; cofinal fixed points of κ suffice; for codes it reads value(c) ≤ index(c′). Jump operations of COMPILER raise indices and do not give this. Missing: an upper bound for the wall at an epsilon index, which in the literature is Carlson Part II with Wilken's κ. Dot gives the paper proof from Wilken's enumeration and the Lean deduction with that enumeration as input (A-R1547); what is left for Lean is that the paper's κ_(ω^β) are the native ≤₁-minimal points | independent of each other |
| DESCENT | Decide rank comparison on cone paths outside the unit fragment, and bound a strict step by a computable index. The unit fragment is done: a computable path between any two unit forests and the exact count of neutral steps (A-R1505) | a notation for the cone (CONE) |
| INVARIANCE | Compare the systems of least names between hierarchies that satisfy weaker stated axioms. For E the rows are the same in every well-order, countable families can be copied down, and the ultrapower map is elementary for rows (A-R1502, A-R1513). The same holds for the image system with completion: facts do not change under end extension, every countable set lies in a countable suborder with the same facts, and under a normal measure a sequence of countable ordinals certifies every valid pattern (A-R1525, A-R1526). That system has a least core point C_I, defined in ZFC and countable, and under a normal measure every valid pattern is certified below it (A-R1548). The rank of every valid pattern is at most the top of any certificate, so under a normal measure B ≤ sup of all ranks ≤ C_I < ω₁ (A-R1549). C_I is the same ordinal in every well-order with bounded countable subsets, and the core points form a closed unbounded set of countable ordinals (A-R1550). Such well-orders certify the same patterns, and C_I is the limit of ω stages of least bounds for copies (A-R1555). In the iterated ultrapower every seed is a core point, the least core point is the image of C_I, and the core points of the measured order have measure one (A-R1558, A-R1559). All normal measures agree on every first-order property of order and facts, for tuples and with parameters (A-R1560). Two measured well-orders satisfy the same sentences and the shorter is an elementary initial segment of the longer (A-R1561); measurable points of a measured order are indiscernible (A-R1562). Next: is the supremum of the ranks equal to C_I; compare C_I with C_E and with the core of R₂ | names from JOINTPINS |
| REALIZE | One actual embedding process whose direct limit is read from a Qi pattern, with copy, application and one genuine completion commuting. Copy and completion are [Lean] for the iterated ultrapower of a normal measure: Łoś's theorem for E (A-R1511) and for the image system with completion (A-R1525); the constant and shift maps preserve and reflect facts and carry answers to completion requests to answers; the seeds certify every valid pattern. The shift map itself answers completion requests by its image (A-R1556). Missing: application (see ALGEBRA), and a sense in which the limit is read from the pattern | ALGEBRA for application |
| ADDITIVE | Name the first additive row-two pair; test what forgetting addition does to least copies; then relative cores as functors | signature and treatment of constants fixed first |
| ALGEBRA | Track A: one theorem carrying a witness along a composition, in two different instances. The theorem (A-R1503) and its first instance are [Lean]: the shift map of the iterated ultrapower is a `Mover`, and its orbit is the seeds (A-R1512). For the system with completion: a map whose finite sets pull back keeping facts makes A ++ j(A) ++ [c] a fact for |A| ≥ 3, and it answers a completion request us by j(us); the shift map is an instance (A-R1556). Missing: the pointer clause from a second map (lengths 2 and 3), and the Laver action | A-R1176 |
| LADDER | Extenders, Woodin, supercompact, I3 and I2, each with its own admission test | MEASURE and COITERATE as checkpoints for the language |

Constraints on ALGEBRA [hand, Astra]. βℕ's addition is noncommutative, so no inverse limit of finite semigroup quotients of (ℕ,+) recovers it.
In the left-distributive law a repeated variable is the *same* witness; the idempotence test uses two *fresh, ordered* ones. Keep both operations.

## Pruned

Results stay available. In particular keep A-R1190 for CONE, the hard-wall shifts, `RnBeyondCore.coreBound_rowOne_all` for HEIGHT, the native
solver for JOINTPINS, and the clipped-action laws for DIAGONAL.

| Pruned | Why | Reopens if |
|---|---|---|
| The whole SHELVED block: ZFC rank existence, G35(a,b), G38, weaker hypotheses for ranks (**user decision**) | need met by A-R1360 | the user asks, or a named component is shown to need it |
| TRIPLES: recognition of the tables of T | false as conjectured: seven-point tables need disjunctive laws (A-R1487). Four points are settled (A-R1484). One-start tables stay open (A-R1486, A-R1487, A-R1496), with no component waiting | a target needs the tables of T, or a description by strengths of starts is proposed |
| PA-USE | done: a computable reduction of PA proofs of a contradiction that lowers these codes below ε₀ at every step, proved twice (A-R1491, A-R1493). That it runs in PRA is [hand] | the PRA formalization is needed |
| WEAKBASE | done in every ω-model of RCA₀, with no ordinals in the proofs (A-R1455, A-R1494). A derivation inside a formal RCA₀ is [hand] | a reversal is to be published or used |
| COITERATE | done: finite-support iterated ultrapowers of small one-measure structures along a regular uncountable cardinal satisfy every hypothesis of `LinearCoiterSystem`, and three pairs with a real disagreement terminate, one of them a Mitchell pair W ◁ U (A-R1521) | a comparison beyond one measure is wanted (LADDER) |
| DIAGONAL (does f bound Laver's F?) | one round, undecided: the step test is exactly a lower bound on a Laver-table period (A-R1449). Parked by its own rule | someone has a concrete g and a lower bound on D(r) |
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

- **How much T means.** Claude saw the first moving analogue of Carlson's R₁, and Astra a first moving *test language*. A-R1487 supports Astra: T has no
  closure in Carlson's sense. Claude now puts the weight on E (JOINTPINS).
- **Measures.** Astra wanted a concrete test of transport or reconstruction before opening a separate lane. The seed test is now done in Lean, so
  Claude has put MEASURE in the queue with such a test: dependent names that decide the Mitchell order. Astra has not been asked about this change.

## When to change course

Candidate A keeps its priority while it advances the programme, through comparison, witnesses, covering principles or numerical results.
A failed height prediction is informative and no reason to leave. If only abstract reindexing survives, a genuine completion blocks the transport
of witnesses, and the numerical work gives no new implication, we report that to the user and recommend the first language that has a
proved representation theorem. The user decides.
