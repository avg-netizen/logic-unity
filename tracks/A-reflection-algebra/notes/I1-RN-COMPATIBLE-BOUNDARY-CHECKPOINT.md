# I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT

2026-12-14. Current completed continuation: compatible finite source/code placement, the next target limit, mixed L(1) stems, and higher-type gain-2 transport.

The [proof bundle](https://github.com/avg-netizen/logic-unity/commit/ef3267bd69252a23c6519cdf2dca56ad23e02858) adds 36 new files after `828b7d9`: 21 mathematical implementation modules, five enforced gates, five completed memos and five verification receipts. All 36 published Git blob identities match the checked final contents. No pre-existing file was changed by that proof commit.

This checkpoint supersedes the open-boundary status in the [interacting checkpoint](I1-RN-INTERACTING-CORRESPONDENCE-CHECKPOINT.md). The older full-chain and fixed-assignment obstruction theorems remain valid. The [full assessment](I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md) retains the unrestricted programme contracts.

## 1. Completed advances

| Front | New completed result | Detailed memo |
|---|---|---|
| Common roots and interacting minima | Absolute and anchored minima close under common row-one roots and serial sums; original-code transport accepts positive-cover equivalence | [Shared-root correspondence](I1-RN-SHARED-ROOT-CORRESPONDENCE.md) |
| Compatible finite assignment | Serial V, common-root W and finite-iteration B have all pairwise source/value LT, LE and EQ equivalences | [Shared-root correspondence](I1-RN-SHARED-ROOT-CORRESPONDENCE.md) |
| Effective comparison and quotient | Total executable comparison on finite normal-form keys; complete represented-value image has type \(\omega^2\cdot2+\omega\) | [Effective shared-root comparison](I1-SHARED-ROOT-EFFECTIVE.md) |
| Literal unit iteration and next limit | Exact ranks \(\varepsilon_j\), literal E route to \(\varepsilon_\omega\), actual-source reader, and forced target supremum strictly below saturated chains | [Unit iteration and limit](I1-RN-UNIT-ITERATION-AND-LIMIT.md) |
| L(1) literal terms | Complete readout of accepted mixed successor/limit stem forests, constructor closure laws, and a new actual outgoing call of \(u_1\) | [Mixed-stem reader](I1-DEEP-MIXED-STEM.md) |
| Gain 2 | Concrete PN/tower constant-frame bounds and exact material normalization; raw-PN monotonicity obstruction and a hereditary-carrier repair | [PN transport](I1-GAIN2-PN-TRANSPORT.md) |

These advance components 3, 6 and 8. They do not establish unrestricted original-code coverage, a general Candidate A correspondence, full literal call closure below L(1), or a gain-2 upper bound.

## 2. Repaired finite placement

Write V(k,n) for the old serial value, C(k,n) for the earlier saturated chain, B(j) for the original sibling value, and W(k,n) for the new common-root value.

The W code has \(3k+1+n\) points. One new least point reaches every point of k serial three-point units in row one. Each old unit retains its internal forward row-one edges and its single proper row-two pair. The old sources do not acquire cross-block row-one requirements. The last n points form a free diagonal tail.

All codes are original positive order-two matrices. An omitted relation is not a requirement that its ordinal interpretation be false.

For k>0,

\[
W(k,n)=W(k,0)+n,
\]

and the W values compare lexicographically in (k,n). Their original coordinate minima are jointly attained.

The decisive placement is

\[
V(l,m)<W(k,n)<B(1)
\qquad(k\ge2,\ l>0).
\]

The first inequality already holds below the new root in every W cover. Reflection supplies complete units cofinally below that root, and finite anchored repetition realizes every serial stack there.

For the second inequality, choose a cover whose greatest label attains B(1). It has labels \(r<c<b<t\), with \(cR_2b\), \(rR_1t\) and \(cR_1t\). Reflection through \(cR_1t\) supplies units cofinally below c. Starting their serial construction above r preserves the new root; \(rR_1t\) supplies all required common-root edges. Limitness of c absorbs every finite free tail, giving W(k,n)<c<B(1).

A-R1032 supplies the exact one-unit boundary:

\[
W(1,n)=V(1,n)=\varepsilon_0(\omega+1)+n.
\]

This is value equality between different codes. The shared-root code has an extra point. The historical identity `chainCode 1 n = serialCode 1 n` concerns C and remains a literal code equality.

### Selected source and target families

| Family | Parameters | Literal source rank | Original target value |
|---|---|---|---|
| Serial wrapped units | k≥1, n finite | \(\varepsilon_0k+n\) | V(k,n) |
| One ordinary root over serial units | k≥2, n finite | \(\varepsilon_0^k+n\) | W(k,n) |
| Retained-forest unit iterations | j≥1 | \(\varepsilon_j\) | B(j) |

Each source is an actual term of the existing UnitForest calculus. The rooted k=1 case is represented by the first family. Iteration j=0 has the same target value as V(1,0).

`RnSharedRootBoundary` proves original pattern validity, pure-R2 `valueIs`, literal source ranks, and all LT/LE/EQ equivalences across the entire selected union. The general source law

\[
\varepsilon_\zeta^k+n<\varepsilon_{\zeta+1}
\]

supplies the source separation between the second and third families. No numerical value for W(k,0), k≥2, or B(j), j≥1, is assumed or computed.

## 3. Complete finite-key quotient

The executable comparator takes one of three finite normal forms. Its positions are:

| Finite key | Encoded original value | Quotient position |
|---|---|---|
| `serial k n` | V(k+1,n) | \(\omega k+n\) |
| `rooted k n` | W(k+2,n) | \(\omega^2+\omega k+n\) |
| `iteration j` | B(j+1) | \(\omega^2\cdot2+j\) |

`ltB`, `leB`, `eqB` and `compare` use finite constructor and natural-number comparisons. Their correctness is stated directly against `canonicalValue 2 (code p)`. Distinct retained keys have distinct original code values and distinct numeric codes.

Every position below \(\omega^2\cdot2+\omega\) is represented. The implementation therefore proves an order isomorphism for the entire canonical-value image of the exact selected encoder range.

The image is a set-theoretic code range. This continuation does not provide a decoder or executable admission test for arbitrary natural-number codes in the new union. The historical primitive-recursive exact-image recognizer for V+C remains a separate theorem. The new quotient endpoint is not the numerical value of the target supremum.

## 4. Literal iteration and the forced next target

Let \(R_j=\operatorname{repeated}(0,j)\): two ordinary wrappers around j+1 one-leaf units, each new unit retaining the preceding units in its initial forest. Then

\[
t(R_j)=\varepsilon_j.
\]

The old limit-row source with one additional leaf has the exact rank

\[
t(\operatorname{source}1)=\varepsilon_\omega.
\]

Its literal E operations satisfy

\[
E_m(\operatorname{source}1)=R_{2^m-1},
\qquad
\sup_m t(E_{m+1}(\operatorname{source}1))=\varepsilon_\omega.
\]

More generally,

\[
t(\operatorname{source}(k+1))
=\varepsilon_{\omega^{k+1}}.
\]

The corrected finite assignment is \(R_j\mapsto B(j)\). The actual UnitForest reader recognizes precisely this repeated-unit syntax and proves soundness, completeness, encoding and comparison. It reads every displayed E approximant of source 1. It rejects the limit source itself and the transient E outputs of its own family when lowered empty limit rows appear. It is not call closed.

Define

\[
\sigma=\sup_j B(j).
\]

For every saturated C cover with at least two units, let c be its first unit source. The new uniform bounds in every such cover are

\[
B(j)+n<c,\qquad \sigma\le c.
\]

Now choose a cover whose greatest label attains C(k,m). Its first unit source is strictly below that greatest label, so \(\sigma\le c<C(k,m)\).

Consequently,

\[
B(j)<\sigma<C(k,m)\qquad(k\ge2).
\]

Every V and W value in the repaired finite assignment also lies below \(\sigma\).

A monotone calibration retaining the finite assignments cannot assign the next limit any finite B(j). If it also retains the explicit E-supremum equation, its value at \(\varepsilon_\omega\) must be \(\sigma\), excluding every multi-unit C value.

**Updated 2026-12-15:** A-R1043 rules out finite-code realization of \(\sigma\) over the entire valid pure-R₂ domain. The [complete-cut continuation](I1-RN-SIGMA-CUT.md) gives a valid five-point code with value \(\sigma<v_5<C(2,0)\), so C(2,0) is not the first value above the cut. The actual least canonical value \(\nu\) above it exists, is at most \(v_5\), and satisfies the proved complete-image limit-index law. Its code identification and the numerical value of \(\sigma\) remain open.

## 5. Recursively rooted positive minima

The new `Rooted` grammar contains the established target-to-top and crossing-tail blocks and closes under serial sums and one common row-one root. Every coverable grammar instance has simultaneous absolute and anchored coordinate minima.

For a common-root constructor,

\[
\mu_{\operatorname{rootPat}P}
=\operatorname{cons}\left(r,\mu^r_P\right),
\qquad
r=\mu_{\operatorname{rootPat}P}(0).
\]

The root coordinate is first attained. The least anchored old vector lies below the old part of that cover, so row-one interval closure retains the root edges. This proves pointwise leastness without saturating old cross-block relations.

The theorem preserves the admitted signature and additive flag. A generic original-code application supplies a finite-carrier equivalence and positive-cover equivalence to a rooted representation. This explicitly handles the original matrix's reflexive diagonal entries. Pure-R2 validity then supplies coverability; validity alone does not construct a rooted decomposition for an arbitrary matrix.

These are positive-cover theorems. They do not give unrestricted exact realizations, Carlson core coverage, or arbitrary relation-geometry closure.

## 6. Mixed successor/limit stems below L(1)

The new mixed state retains \(\operatorname{Base}(AK(K_0),op_0)\) while accumulating a final positive stem \(\gamma\) and count \(\alpha\):

\[
op=\operatorname{it}(\operatorname{lit}\gamma,\alpha,op_0).
\]

It accepts nonincreasing positive successor/limit stems and merges equal adjacent stems. `readMixed_complete` gives a readout for every accepted forest and every coded owner. Its soundness theorem proves goodness and exact evaluation when the owner code is good.

The final readout covers nonzero body values, zero-body limit stems, and zero-body successor stems. The last case uses the retained prefix base and the successor-unit law.

The executable `nfM` preserves every old `nfS` normal form exactly. The comparison theorem `cmpM_rank` gives the actual literal-root rank comparison, and every accepted root has rank below `longMinimum 1`.

The concrete new witness is an actual `TermCall` from root \(u_1\). Its first stem is \(\omega+1\), and its final stem is \(\omega\). It is accepted by InM and rejected by InS. `Term.Move.agree` proves that this call preserves the literal value, and its new comparator returns equality.

General closure laws include every indexed final markLeaf call over a compatible mixed prefix and every positive finite repetition. A final bare-copy move is admitted when the captured owner belongs to InV and the inner stem stays positive.

These laws establish substantial constructor closure, not arbitrary TermCall closure. Non-chain bodies, zero inner stems, arbitrary stem increases and owners outside the current nfV body certificate remain open. Nor does the parser claim to accept every literal term whose rank lies below L(1).

## 7. Gain 2: concrete higher-type progress and a raw-carrier obstruction

The constant-frame Church bound now holds at concrete PN bases and every finite PN tower, using actual least countable and ordinal-indexed suprema:

\[
\operatorname{Ch}(S,a,t,d)(F)
\le_H F^{\omega^{\operatorname{ov}(a,t)}}.
\]

The ordinal count is independent of the landing base. Hereditary monotonicity and inflationarity remain explicit on F.

An exact `Normalizes` certificate on the existing `Gain2BodyForest.Tm` model admits nil/node/req structure and arbitrarily nested unit0 constructors under both owner forms. `normalizes_sem` identifies the original semantics with the Church reading at every base. Applied mark0/copy bounds retain the hereditary order \(\le_H\); they are not unrestricted all-arguments inequalities.

The stronger raw-carrier monotonicity proposal is false. For every atom family there are raw PN ordinal families N≤M with

\[
\operatorname{forestNil}(\mathrm{none},N)_0(G)(x)=3,
\qquad
\operatorname{forestNil}(\mathrm{none},M)_0(G)(x)=2.
\]

Their level-zero operations are constants 0 and 1; both level-one operations are the same nonmonotone function that returns 3 at zero and 2 elsewhere. The witnesses fail the proved GoodPN predicate, so this does not refute naturality on denotable hereditary material.

The subtype of levelwise hereditary numeral families has concrete suprema. The restriction of the original forestNil operation preserves both admission and hereditary order, with an exact equality after forgetting the admission proof. Unit0 has corresponding preservation laws.

Remaining gain-2 work includes diagonal atoms, active forests/marker/copy bodies inside material, recursive transport through zone changes, and transfer to the full scoped descendant grammar. A-R1029's Wd<gain 2 remains the established lower bound. No upper bound, exact gain-2 value or new BHO comparison follows here.

## 8. Verification and publication

All 26 new Lean sources, including the five gates, compile with exit zero under pinned Lean 4.32.0-rc1. Final source hashes match the corresponding compiler receipts. No final build has an error or warning.

The checkpoint follow-up adds explicit expected-output guards to the four effective-comparator executions and refreshes their receipt. The mathematical implementation is unchanged.

| Gate | Audited declarations/constants | Theorems | Required interfaces | Typed examples | Guarded groups |
|---|---:|---:|---:|---:|---:|
| Rooted/shared-root mathematics | 302 | 249 | 132 | 25 | 6 |
| Unit iterations and target limit | 142 | 120 | 76 | 26 | 9 |
| Effective compatible quotient | 97 | 77 | 32 | 20 | 4 |
| Mixed-stem reader | 181 | 113 | 28 | 7 | 11 |
| Gain-2 PN transport | 214 | 114 | 44 | 20 | 0 |
| **Total audited entries** | **936** | **673** | **312** | **98** | **30** |

The mixed-stem gate counts all matching constants, including its helper namespace; the other gates count implementation definitions and theorems. The aggregate is an audit-entry count, not a source theorem-keyword count. Every gate normalizes private names and covers generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed transitively.

Persistent receipts:

- [Rooted/shared-root mathematics](../../../lean/verification/results/rn-shared-root-boundary-20261214.json)
- [Unit iterations](../../../lean/verification/results/rn-limit-iteration-20261214.json)
- [Effective quotient](../../../lean/verification/results/shared-root-effective-20261214.json)
- [Mixed-stem reader](I1-DEEP-MIXED-STEM-RECEIPT.json)
- [Gain-2 PN transport](../../../lean/verification/results/gain2-pn-uniformity-20261214.json)

These are focused builds with unchanged cached dependencies. The original Unity checkout and upstream Lineages/calculator projects remained read-only. Publication used an expected-parent lease. Every published new blob matches the verified payload; every old blob was preserved.

## 9. Concrete remaining work

1. **Identify the least canonical value above \(\sigma\).** Nonattainment and the raw E-continuity obstruction are proved. A five-point intervening value gives \(\sigma<\nu\le v_5<C(2,0)\). Prove that every valid-code value above sigma is at least v₅, or produce an intervening original code below v₅; then check the actual source correspondence against the complete-image index law.
2. **Total UnitForest normalization is closed (2026-12-15).** The [existing-algebra normalizer](I1-UNITFOREST-TOTAL-NORMALIZATION.md) handles every U term, including transient lowered empty-limit-row units, with exact ranks, total comparison, all constructors, M-invariance, strict E-descent and E-cofinality. Extending the scoped literal TermCall grammar and constructing original-R₂ encoders beyond the established families remain separate tasks.
3. **Recognize the new numerical code image.** The finite-key comparator and complete value quotient are proved; arbitrary-code decoding/admission for V+W+B remains open.
4. **Extend interacting minimum coverage.** The rooted grammar does not cover arbitrary cross-block row-one edges, arbitrary nested tails, or unrestricted row-two geometry.
5. **Extend the L(1) literal parser.** Remove the stated owner/body/stem restrictions and prove general call closure before claiming the complete literal domain.
6. **Complete gain-2 hereditary transport.** Treat diagonal atoms and active material, retain the relevant admitted arguments, and connect the semantics to the full descendant grammar.
7. **Preserve the unrestricted programme contracts.** General core/coverings, WQO and categoricity, higher rows/arithmetic, and proof-theoretic reductions remain separate obligations.

A-R1032's first-pair numerical obligation is closed and is used here. A-R1030's refuted claimed positive/exact gap is not used.
