# I1-RN-CORRESPONDENCE-AUDIT — exact scope of the obstructions

2026-12-14. Candidate A; independent mathematical and source audit of A-R1004
at snapshot `00f87cc`. Section 7 records the concurrent A-R1006 advance at
`bfb28824af9024aa48ca6c2cbbedd90f8d1efbc7` and updates the historical findings.
This memo records a completed audit, not a new correspondence theorem.
Grades below distinguish Lean theorems already in the repository, direct logical
consequences, and claims that still require formalization.

## 1. What the covering no-go actually excludes

**Existing Lean result:** `RnCorrespondenceCap.no_covering_functorial_map`.
It assumes all four of the following, for one assignment from literal Qi patterns:

1. Every image is a finite positive order-2 diagram with a designated point.
2. Every Qi realization covering is sent to a positive-diagram covering that
   carries the designated point to the designated point.
3. Every image diagram has a cover in the chosen ordinal relations.
4. Whenever a source has rank alpha, the least value of its designated point is
   g(alpha), for a fixed strictly increasing g.

The rank-1-to-rank-0 covering in
`PatternCoverings.covers_not_rank_monotone` contradicts these assumptions.
The witness patterns are valid, so restricting the theorem to all valid patterns
does not evade it. Restricting to a smaller class that excludes the obstruction
can evade it.

**Correction to A-R1004:** this does not prove that every correspondence past
epsilon-zero must use a normal-form grammar. It excludes the conjunction above.
Possible remaining targets include a restricted class of literal patterns, a
different source morphism, a map that does not preserve marked points under every
covering, or a non-rank-faithful map. A normal-form grammar is one motivated option,
not a necessary consequence of the theorem. The theorem is not specifically a
higher-level obstruction: its counterexample already has ranks 1 and 0.

The existing level-one bridge uses its ordered-forest structure and explicit
least-extent formula. It is not claimed to preserve every realization covering
of `PatternCoverings.Covers`; the no-go therefore does not contradict it.

## 2. Positive diagrams, values, and isominimality are separate notions

`RnCorrespondenceCap.Pat2` is an arbitrary finite carrier with binary relations.
It does not require reflexivity, nesting, transitivity, or the respecting laws of
a Carlson/Wilken pattern. Its `Cov` preserves positive relation instances only.
Its `leastVal` minimizes one coordinate separately over such covers.

Consequently, `leastVal_mono` is an abstract covering law. By itself it proves
neither that all the images are genuine pure order-2 patterns nor that their
separately least coordinates form a single pointwise least realization.
Cover existence is an explicit hypothesis in the monotonicity theorem.
It must also be supplied whenever `leastVal` is used as an attained value.

The upstream definitions distinguish the relevant demands:

- `OriginalProblems.Patterns.pattern` imposes finite respecting-pattern laws.
- `covers` preserves the specified positive relations.
- `valueIs` asks for the least attainable maximum.
- `exactRows` asks for agreement of the actual relations, including negative
  information, not merely preservation of a selected positive fragment.

Wilken's 2018 paper proves the additional theorem that respecting forests of
order 2 have isominimal realizations, and that these are pointwise least among
all covers. This is a substantive theorem about that class and ambient R2.
It is not built into the unrestricted `Pat2` definition.

The core is the union of all coordinates of isominimal realizations. A
descriptive pattern for alpha needs its isominimal image to contain alpha;
alpha need not be its maximum. Thus a marked-coordinate calibration, a
least-maximum calibration, and a description of the whole core cannot be
silently identified.

**Source:** Wilken, *Pure patterns of order 2* (2018), introduction and
Corollaries 4.8–4.10, in
`../inverse/logic-lineages/gunnar-wilken/text/2018-pure-patterns-of-order-2.txt`.
See also `../inverse/logic-lineages/lean/OriginalProblems/Patterns.lean`.

## 3. The strict endpoint in the pair cap matters

**Existing Lean result:** `pair_cap` assumes

    rows 1 a b, p < q, q < b, rows 2 p q.

Its reflected witnesses lie strictly below a. The inequality q < b expresses
that both witnesses belong to the prefix structure with domain b.

This does not apply merely from q = b. A positive diagram whose last point is
the target of its first strict order-2 edge is not excluded. In particular,
the least order-2 pair itself is compatible with the cap.

With `PairTargetsAbove rows T`, the consequence is T < a. The root obstruction
therefore excludes the proposed small root only when it must reach a point
strictly above an already completed pair. It does not independently establish
that every putative rank-epsilon-zero-plus-one image has that shape.

The draft's use of the root obstruction needs the following bridge obligations
to be stated: the unit image contains the pair; the successor image retains
that pair; a new point lies strictly above its target; and the root reaches
that new point by order 1. The Lean theorem proves the contradiction after
those obligations are supplied. No encoded unit-to-successor map was present
in the initial A-R1004 snapshot. A-R1006 subsequently supplies four explicit
candidate diagrams; see Section 7.

**Source:** `lean/LogicUnity/CrossRepo/RnCorrespondenceCap.lean`,
`pair_cap`, `root_above_pair`, and `root_form_obstruction`.

## 4. The two proposed extent probes need an image specification

In the initial A-R1004 snapshot, the strings `p_ep·N(0)` and `p_ep·N(3)`
specified only source-side tests. Computing a least R2 realization also needs
an explicit target carrier, required relations, a designated point or maximum,
and an ambient presentation. Intended negative relations must be specified.
A-R1006 subsequently defines the positive diagrams K, K0, A1 and F and supplies
conditional least-top theorems; the missing-image criticism is resolved for
those four specified examples, subject to the distinctions in Section 7.

A useful initial choice is a unit diagram U representing the least
order-1 predecessor of a strict order-2 pair, followed by a free top point.
For any nonempty positively realizable diagram, appending a point with no new
positive relation requirements makes its least maximum the successor of the
old least maximum. This is an ambient-order law, not yet a proof that this
operation translates either specific Qi row constructor. The successor-law
lane is formalizing the law separately.

For a genuine correspondence, fix a source grammar and its raw-row encoder,
a computable finite-diagram encoder Phi, and the ordinal normalization g.
Then state separately:

- admissibility and cover existence for every encoded target;
- the exact equation between source rank and the target's attained value;
- the constructor equations, including which source constructor appends a
  free top and which introduces a relation;
- the chosen morphism law and the marked-point convention;
- the E/fundamental-sequence law, if one is intended.

This closes the vacuity in `Target_Level2_R2_Bridge`, whose current definition
never uses the target relations in its conclusion and admits the one-point
example in `TargetAudit.target_level2_trivial`.

## 5. The stage-crossing claim has an extra quantifier

Suppose, explicitly, that R is the supremum of the BO stage values s(n), and
that BHO < R. The valid conclusion is

    exists n, BHO < s(n).

The negation would give `forall n, s(n) <= BHO`, hence R <= BHO.
Neither this argument nor the value R = psi(Omega_omega) singles out n = 2
or n = 3. Fixing the crossing stage requires a further stage-alignment theorem
or conjecture.

Thus A-R1004's statement that Qi's announced value predicts gain 2 > BHO
must be labelled as a prediction of the additional stage alignment proposed
in A-R966 G4. Finding gain 2 below BHO would refute that alignment; it would
not alone refute the announced total rank. Showing every BO stage at most BHO
would refute the announced rank, provided the supremum formula and the
comparison with psi(Omega_omega) have been established.

Likewise, unequal numerical stage landmarks refute their proposed literal
identification. They do not prove that no correspondence can commute with E:
there is no specified target E-operation in the audited statement, and a
different normalization or stage reindexing has not been excluded.

**Sources:** `notes/A-R1004.md`, `notes/A-R966.md` (G4),
and `notes/drafts/I1-RN-CORRESPONDENCE-draft.md` (T4).
This section is a logical audit; it does not assume an unproved exact value
of gain 2 or identify the current lower bound with BHO.

## 6. A conditional continuity obstruction for the extent form

Let e = epsilon-zero and T = e*(omega+1). Wilken's least strict order-2 pair
has target T. The familiar unit configuration with its least order-1
predecessor therefore has least maximum T, while its predecessor has value e.
These are different choices of marked value.

Assume an extent encoding satisfies all of these conditions:

1. It agrees with the existing level-one forest extent encoding on the
   E-approximants of the unit.
2. Those approximant extents have supremum e.
3. It sends the unit to the standard configuration whose least maximum is T.
4. Its target fundamental sequence is required to be cofinal in the unit's
   least maximum.

Then conditions 1–2 force that supremum to be e; conditions 3–4 force it to
be T. Since e < T, the four requirements are incompatible.
This is a conditional mathematical obstruction, not a kernel-checked result
in this audit. It pinpoints the missing operation-level test more precisely
than comparing a few BO stages.

**Paper deduction, checked with the inventory lane:** a coverable finite
positive order-2 diagram with a proper order-2 edge has least maximum at
least T. Without such an edge, its order-1 constraints can all be realized in
a sufficiently long finite order-1 chain below e; order-2 constraints are
then diagonal and follow from reflexivity. The latter supplier uses the
pure-R1 finite-pattern realization theorem and the agreement of the initial
R1/R2 structures. Consequently no least maximum lies in [e,T).

This extends beyond respecting forests to arbitrary coverable positive
`Pat2` diagrams, but still depends on those actual-R2 supplier facts.
It does not exclude e from the core: e is an internal coordinate of the
unit's isominimal realization, whose maximum is T. The inventory lane is
formalizing the gap theorem with its low-realization supplier explicit.
That work must be distinguished from formalizing the literature supplier
itself.

The extent route therefore remains available only with its intended
normalization and continuity requirements stated. A discontinuous strictly
increasing rank rescaling is consistent with these observations; a bridge
preserving all the stated cofinality requirements is not.

**Sources:** `BridgeLevel1.bridge_level1` and `bridge_canonical`;
Wilken, *Pure Sigma2-elementarity beyond the core* (2021), introduction,
in `../inverse/logic-lineages/gunnar-wilken/text/2021-pure-sigma2-elementarity-beyond-the-core.txt`;
Wilken (2018), cited above.

## 7. Concurrent A-R1006: progress and remaining proof boundaries

A-R1006, `RnTopPoint.lean`, and `I1-RN-TOPPOINT-draft.md` arrived concurrently
at commit
[`bfb28824af9024aa48ca6c2cbbedd90f8d1efbc7`](https://github.com/avg-netizen/logic-unity/commit/bfb28824af9024aa48ca6c2cbbedd90f8d1efbc7).
They were read after the initial audit. The earlier missing-image observation
is historical, not a claim that these new definitions are absent.

### 7.1 What is newly supplied

The module defines four concrete positive diagrams:

| Diagram | Required nontrivial relations | Intended source |
|---|---|---|
| K, three points | 0 <=1 2; 1 <=2 2 | p_ep |
| K0, four points | K's relations; free new top | p_ep followed by N(0) |
| A1, four points | 0 <=1 3; 1 <=2 2 | p_ep followed by N(3) |
| F, three points | 0 <=2 1; free new top | the proposed children forest |

The order of the carrier makes each displayed off-diagonal relation strict.
The named diagrams leave other relations unspecified rather than asserting
their negations.

The new general laws `pair_cap_rel`, `target_cap` and
`root_limit_of_pairs` add parameterized reflection. They use `presents`
and availability of rows 1 and 2; no Wilken ordinal-calibration hypotheses
occur in those statements. The last law strengthens the earlier one-pair
obstruction to cofinally many pairs below the root.

For the numeric calibration, write e = epsilon-zero, w = e*omega, and T = w+e.
The module states and proves, from named supplier hypotheses, least top T for
K, T+1 for K0 and F, and w*omega+w+e+1 for A1. This is concrete progress on
the two proposed extent probes.

### 7.2 The conditional theorems do not certify more than their conclusions

`LeastPair`, `PairsBelow`, `PairsFrom`, and the actual witnessing relation
instances remain arguments to the numeric theorems. A standard-axiom audit
of those theorems checks implications from these arguments; it does not
prove the arguments true in the actual pure-R2 presentation. The new draft
properly lists its source and hand calculations for the suppliers.

The theorem conclusions still distinguish top minima from full isominimal
embeddings:

- `K_leastTop`, `K0_leastTop`, `F_leastTop`, and `A1_leastTop`
  minimize the top coordinate over positive covers.
- `K0_exact` proves three missing order-1 relations from earlier points
  to the new top. `A1_exact` proves two such missing relations. These
  are useful signed facts at the top, not the complete signed diagram or
  a pointwise leastness theorem.
- `A1_leastTop` takes some root r < w*omega+w satisfying the required
  order-1 relation. Its conclusion does not identify r with w*omega.
  `root_ge` supplies the lower bound w*omega <= r. Thus the draft table's
  fully numerical least-realization tuple needs the stated literature/hand
  root evaluation in addition to this Lean theorem.
- `tops_ordered` orders the displayed ordinal expressions. It neither
  defines a class-wide Phi nor proves that its top factors through Qi
  rank for every term. The current code identifies the proposed Qi
  sources in documentation and cites their earlier rank results.

Accordingly, `theoremD_top_law_fails` refutes the displayed Theorem-D
equation for the chosen A1/F diagrams under the named suppliers.
`A1_shifted_law` proves one shifted identity under the same suppliers.
Neither theorem gives a general shifted law or a class-wide TP-ord bridge.
A-R1006's status section already treats the order reading as open.

### 7.3 The continuity test is an additional requirement

The new draft correctly points out that the level-one principal-sum
normalization is not continuous at every limit: P(omega) = omega+1 while
the finite approximants have supremum omega. Therefore compatibility with
E does not, by itself, mean equality between a pattern's least extent and
the supremum of its approximant extents.

Section 6 remains a valid conditional obstruction at epsilon-zero. At
that particular boundary the level-one principal-sum extents are cofinal
in epsilon-zero, so they cannot also be cofinal in K's least top T.
Its conclusion is only that this proposed encoding cannot satisfy the
additional *extent-cofinality* requirement. It does not refute every
possible E-compatibility law.

For a corrected target, write the actual diagram operation corresponding
to E, including its action on the chosen marked coordinate or normalization.
Then prove the relation it imposes on least values. Continuity may be a
conclusion in some fragments, but it must not be inserted as an automatic
condition of every correspondence.

## 8. Semantic review of the new general-law modules

A second completed task reviewed the new source statements and their task
memos without duplicating the integration compiler gate:

| Module | Semantic assessment |
|---|---|
| `RnFiniteDiagramCap` | The finite matrix, scope, fixed-parameter and strict-prefix hypotheses match the one-block reflection proof. Arbitrary chain lengths are uniform and their numerical thresholds remain inputs. |
| `RnExtentGap` | The proper-edge/no-proper-edge split is valid for positive diagrams. Coverability excludes backward row-2 requirements; the greatest-point hypothesis is essential and present. |
| `RnExtentSuccessor` | Attainment is coordinatewise, restriction/extension proves the exact successor law, and the code does not infer simultaneous pointwise minima. |
| `RnExtentContinuity` | The principal-sum squeeze proves the specific epsilon-zero limit, and the `toUp` conversion connects the actual PhiW expansion sequence to the existing level-one extent calibration. The obstruction is explicitly extent-cofinality, not arbitrary E compatibility. |

The low-chain supplier in the gap memo has a valid paper construction.
For theta_0=1 and theta_(k+1)=omega^theta_k, the pure-R1 reach recursion
gives

    lh(theta_k) = theta_k + theta_(k-1) + ... + theta_0.

Every partial sum of this descending tower sequence has the same final
endpoint. The sequence is therefore a finite order-1 chain of arbitrary
length below epsilon-zero. Initial pure-R1/R2 agreement transfers it to
the intended R2 supplier. This confirms the mathematical construction;
the actual-R2 agreement and least-pair inputs remain outside the newly
formalized conditional theorem.

The raw successor statement quantifies over arbitrary index j.
Its conclusion is `HasRankRaw`, not validity of the appended literal
pattern. The source docstring and successor memo were amended by their
owner to state this explicitly: a valid-pattern application still needs an
admissible index and a separate validity argument.

No semantic blocker was found in these four modules. The review did not
run a second build or certify the literature suppliers as Lean results;
the integration receipt records compilation and axiom audits.

## Completion record

The three correspondence files, their source-side covering definitions,
the upstream finite-pattern semantics, the level-one bridge and the target
audit were read. The cited Wilken introduction passages were checked. The concurrent A-R1006
note, draft and Lean source were also read at their exact commit.
No original source file or upstream package was changed during the audit.
This memo is the audit deliverable. New Lean proofs and corrections to the
older status notes belong to the integration task.
