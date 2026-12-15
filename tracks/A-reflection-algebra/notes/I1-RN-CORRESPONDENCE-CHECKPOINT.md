# I1-RN-CORRESPONDENCE-CHECKPOINT — laws, the first extent gap, and the remaining bridge

2026-12-14. Candidate A / Carlson–Wilken R_n correspondence.
Verified proof milestone: [`d951d70`](https://github.com/avg-netizen/logic-unity/commit/d951d70ac19b867517939111c91e74fe1d564b3b).
Built on A-R1006 at `bfb28824af9024aa48ca6c2cbbedd90f8d1efbc7`.

**Completed continuation:** [`0f581e1`](https://github.com/avg-netizen/logic-unity/commit/0f581e10779b2cb8fb33daa21cd053f860d7322e)
proves the pure-R₁ semantic bridge and initial reduct, discharges the
low-realization supplier, and verifies finite ordinary wrapping with exact
target signatures. See the [continuation checkpoint](I1-RN-REDUCT-CHECKPOINT.md)
for five further modules, their memos, and the 143-theorem audit. The numerical
first-pair bound remains explicit.

**Latest continuation:** [canonical first pairs and pointwise least wrappers](I1-RN-FIRST-PAIR-CHECKPOINT.md)
at `723af34` also proves the weaker gap [ε₀, ε₀+ω+1) directly from pure-R₂
semantics. The sharper numerical interval in this first milestone retains
its stated first-target hypothesis.

## 1. Result

This first milestone established four general Lean laws and a corrected
specification of the correspondence's open part. There is still no map on a natural
class of Candidate A terms that transfers Carlson's core, coverings/WQO,
categoricity, or a full ordinal notation system.

The strongest new obstruction concerns **least maxima**. Under the explicit
pure-R₂ semantic suppliers, every coverable finite positive diagram has least
maximum either below ε₀ or at least ε₀·(ω+1). Its minimum cannot lie in the
half-open interval [ε₀, ε₀·(ω+1)). This excludes identity calibration for the
unit and for both proposed successor/child probes, independently of the
chosen finite positive image.

A positive law survives: appending an isolated greatest point increases
least extent by exactly one and preserves every earlier coordinate minimum.
Qi's raw root append also increases rank by one. This supplies a successor
step for any seed calibration that has already been justified.

At the first unit limit, the existing level-one forest extents are cofinal
in ε₀. An image containing a strict row-2 edge has least maximum strictly
above that supremum, under the first-pair bound. The stronger gap result
excludes equality for every finite positive image. Thus the unchanged
level-one extents cannot also be required to form an extent-cofinal sequence
for the unit image.

These conclusions do not refute A-R1006's order-only TP-ord proposal. The
principal-sum extent normalization is already discontinuous at other
level-one limits. A new bridge must state its actual limit law.

## 2. Completed task memos

| Task | Main result | Grade | Memo |
|---|---|---|---|
| Audit the existing correspondence claims | Exact scope of the covering no-go, strict pair endpoint, least top versus isominimality, and the BO-stage quantifier | Source and logical audit | [Correspondence audit](I1-RN-CORRESPONDENCE-AUDIT.md) |
| Generalize the pair cap | Reflection of every finite signed diagram with fixed parameters; arbitrary finite chains at every available relation label | Lean from `presents` | [Finite-diagram caps](I1-RN-FINITE-DIAGRAM-CAPS.md) |
| Prove the successor law | Coordinate minima are attained individually; isolated new top has least value old extent + 1; raw Qi root rank also + 1 | Lean, arbitrary ordinal rows | [Extent successor](I1-RN-EXTENT-SUCCESSOR.md) |
| Locate the first forbidden extent interval | No least maximum in [C,T) from first-pair and low-diagram suppliers; exclude ε₀+1 and ε₀·ω conditionally | General law in Lean; pure-R₂ suppliers paper/literature | [Extent gap](I1-RN-EXTENT-GAP.md) |
| Test the actual first-unit approximants | Principal-sum extents of the PhiW dyadic forest sequence have supremum ε₀; a strict pair forces a jump | Cofinality in Lean; R₂ application under explicit suppliers | [Extent cofinality](I1-RN-EXTENT-CONTINUITY.md) |

Each task memo was written when that task completed. The audit was amended
when the concurrent A-R1006 commit became available.

## 3. Finite diagrams give uniform R_n constraints

Suppose `rows r a b` in a presenting structure, with positive allowed
reflection level r. Any finite quantifier-free matrix, with finitely many
parameters already below a, has a realizing tuple below a exactly when it
has one below b. Negative tests are permitted; addition-graph tests use the
language's explicit arithmetic flag.

For a strict k-chain of n edges, if every last point is at least T_n,
then any such chain lying wholly below b forces T_n < a.
Hence a root at or below T_n cannot reflect past a completed such chain.
This holds for every finite n and every available relation label k.

The relation label k, number of vertices n+1, and quantifier complexity r
are separate quantities. No correspondence between Qi's row step and one
of those quantities is assumed.

These are obstruction schemas, not numerical evaluations of T_n.
No chain threshold is identified here with BHO, an ID_n ordinal, or a BO gain.

## 4. The first extent gap

Let e=ε₀ and T=e·(ω+1). The suppliers are:

1. Every strict pure-R₂ pair has target at least T.
2. Every coverable positive diagram with only diagonal row-2 constraints
   has a cover below e.

At this first milestone the second supplier was a paper deduction from
finite row-1 chains below e and initial R₁/R₂ agreement. The continuation
now proves it in Lean using actual greedy chain-forest realizations, a syntax
bridge between the two pure-R₁ semantics, and the closed-endpoint initial
reduct. See [the discharged supplier](I1-RN-GAP-REDUCTION.md).

A diagram with a proper row-2 edge has every maximum at least T. A
diagram without one has a cover below e. These two cases prove the gap.

The original `RnExtentGap` interface retains both suppliers. The stronger
`RnGapReduction.epsilon_gap_of_pairTargets` derives the second from the
first, leaving only the numerical first-target bound explicit.

The core is a different object. In the familiar least unit configuration,

    ε₀ <₁ ε₀·ω <₂ ε₀·(ω+1),

ε₀ is an internal coordinate, while the maximum is T. The gap in least
maxima therefore leaves that core coordinate intact. No simultaneous
pointwise-minimum theorem follows merely from attainment of individual
coordinate minima.

## 5. Relation to A-R1006

A-R1006 arrived while this work was in progress and was retained as the base.
It defines four explicit diagrams, K, K0, A1, and F. Its conditional least
tops are compatible with the gap:

| Candidate A configuration | Recorded rank | A-R1006 least top |
|---|---|---|
| p_ep | ε₀ | ε₀·(ω+1) |
| p_ep·N(0) | ε₀+1 | ε₀·(ω+1)+1 |
| p_ep·N(3) | ε₀·ω | ε₀·(ω²+ω+1)+1 |
| The corresponding children forest F | ε₀+1 | ε₀·(ω+1)+1 |

Those evaluations retain named literature hypotheses and witnessing
relations. Their least-top equations and selected negative top relations
do not themselves establish the complete signed diagram or a simultaneous
pointwise least realization. The full numerical A1 root tuple additionally
uses the stated paper/literature evaluation.

The new successor law explains K→K0 as an instance of a general positive
extension principle. The gap excludes the stronger request that either
probe's least top equal its untransformed Qi rank. A-R1006's TP-D recursion
is a different, more specific equation; its reported failure is not being
identified with identity calibration.

## 6. Corrected logical boundaries

The covering no-go of A-R1004 excludes a total map preserving all the stated
Qi realization coverings, preserving designated points, admitting covers
for all images, and sending ranks through a fixed strictly increasing
value transform. It does not force every correspondence past ε₀ to use
normal forms. A smaller raw-row class or a different morphism can also
avoid that conjunction.

The pair cap needs the pair target strictly below the larger prefix.
A pair ending at that prefix endpoint supplies no witness inside it.

If a BO rank is the supremum of stage values and lies above BHO, some
stage must cross BHO. This does not specify gain 2 or gain 3. The early
crossing prediction belongs to the extra stage-alignment conjecture.
Unequal landmark values also do not establish failure of E-commutation
without an explicit target operation.

## 7. Programme effect and next proof obligation

This advances the R_n interface in components 1 and 8, and supplies
constraints relevant to components 3 and 6. It does not complete those
components. No new large-cardinal lower bound or general I-1 solution
is claimed.

The surviving constructive target must fix a source class and encoding,
a target positive or signed diagram, the coordinate or extent convention,
a computable comparison, and the normalization's successor and limit laws.
For TP-ord on unit forests, the unresolved constructor is the limit-row
image. A-R1006 already explains why putting it blindly below the unit's
pair target causes trouble.

The continuation completes the pure-R₁ calculator and initial-agreement
route to the low-realization supplier. The numerical first-pair theorem
remains to be formalized. A separate constructive task is to define the limit
constructor of the proposed unit-forest encoder and prove one exact
comparison theorem for it; finite ordinary wrapping now supplies a proved
consistency constraint. Neither task requires an open-ended census.

## 8. Verification and publication record

The four new modules were rebuilt with pinned Lean 4.32.0-rc1. The focused
gate checked 76 theorems in their namespaces, including 21 required
interfaces, collecting dependencies transitively. Only `propext`,
`Classical.choice`, and `Quot.sound` were permitted.

- Gate: `lean/verification/i1/RnCorrespondenceAudit.lean`.
- Receipt, source hashes, compiler pin, and reproduction commands:
  `lean/verification/results/rn-correspondence-20261214.json`.
- The gate is a focused rebuild; it is not a new full-project build.
- Existing dependency caches were used. Literature suppliers are hypotheses,
  not axioms added to the environment.

The starting local branch was `work/i1-recovery-20261212` at `00f87cc`,
with no tracked edits and with pre-existing untracked artifacts. Its concurrent
successor `bfb2882` was incorporated before publication. The exposed original
checkout was read-only, so edits and verification used an isolated copy.
The original untracked files, including `Gain2Calibration.lean`, were preserved.
Before the documentation push, the concurrent A-R1007 gain-2 commit
`6bdc0e4e4f577f8a5a7b9f988e056f999483427b` was retained, including its
programme-table update and the newly published Gain2Calibration files.
Only the listed R_n work was added by this continuation to the existing branch.
