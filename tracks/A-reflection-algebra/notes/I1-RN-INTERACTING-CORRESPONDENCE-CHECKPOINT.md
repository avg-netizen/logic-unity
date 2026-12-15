# I1-RN-INTERACTING-CORRESPONDENCE-CHECKPOINT

2026-12-14. Historical interacting-chain and fixed-assignment checkpoint.

**Current status:** the [compatible-boundary continuation](I1-RN-COMPATIBLE-BOUNDARY-CHECKPOINT.md), published in [`ef3267b`](https://github.com/avg-netizen/logic-unity/commit/ef3267bd69252a23c6519cdf2dca56ad23e02858), replaces the two conflicting selected assignments, proves the complete V/W/B value-image quotient ω²·2+ω, identifies the next unresolved target supremum σ, extends the mixed-stem reader and proves concrete PN transport with a raw-carrier obstruction. The full-chain C theorems, V+C numeric recognizer/quotient and fixed-assignment reversal below retain their original scope.

Proofs, six acceptance gates, five completed task memos, and five verification receipts are published in [a3a3d78](https://github.com/avg-netizen/logic-unity/commit/a3a3d78d6ab78b438fce7f82110524357bd0200d), directly after Claude's [A-R1032](https://github.com/avg-netizen/logic-unity/commit/46926501b0f3bb0ab4847d4fad5cd0c9be2b6711). This checkpoint supersedes the open-boundary statements in the [serial checkpoint](I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT.md). The [full assessment](I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md) retains the unrestricted programme contracts.

## 1. Completed advances

| Front | Completed result | Detailed memo |
|---|---|---|
| Several row-two targets with first-row interactions | Every coverable block whose proper row-two targets reach its greatest point in row one has simultaneous absolute and anchored minima; these blocks have finite serial closure | [Target-to-top minima](I1-RN-TARGET-REACH-MINIMA.md) |
| Ordinary-rooted interacting units | An actual UnitForest encoder requires first-row edges across unit blocks, preserves source-rank comparison, and places every old serial value below each new multi-unit root | [Interacting chains](I1-RN-CROSS-BLOCK-CHAINS.md) |
| Original-code computation | Primitive-recursive admission and all three comparisons on the old/new exact encoder union; its entire value quotient is ω²·2 | [Interacting chains](I1-RN-CROSS-BLOCK-CHAINS.md) |
| Limit-row placement | Crossing-tail simultaneous minima; a sibling source/code family with complete internal comparison; a proved reversal excludes combining its fixed assignment with the rooted-unit assignment | [Limit-row placement](I1-RN-LIMIT-ROW-PLACEMENT.md) |
| L(1) successor stems | Transfinite block evaluation and an executable strict extension of InW accepting A-R1031's rejected literal call; exact rank comparison on accepted roots | [Successor-stem reader](I1-DEEP-SUCCESSOR-STEM.md) |
| First-pair numerics | A-R1032's unconditional witness instantiated in serial, interacting-one-unit, sibling-zero, and original pair-tail values | [First-pair integration](I1-RN-FIRST-PAIR-INTEGRATION.md) |

These results advance programme components 3, 6 and 8. They do not identify all original order-two patterns with Candidate A or discharge unrestricted II-3.

## 2. Genuine cross-block first-row edges

Write V(k,n) for the earlier serial-unit value and C(k,n) for the new chain value, with k>0 and n finite. The new original numerical code has 3k+n points. Its first 3k points contain k consecutive three-point units. Row one contains every forward relation in that active prefix. The only proper required row-two pairs are the adjacent source/target points of the individual units. The final n points have diagonal required rows only.

The full active first row crosses every chosen unit boundary. Original pattern validity and coverability are proved. Required edges are positive constraints; an omitted edge does not assert the corresponding ordinal relation is false.

For every cover f of a chain with k≥2,

\[
V(l,m)<f(0)\qquad(l>0,\ m<\omega).
\]

The first unit lies strictly below the greatest active point already at k=2,n=0. Its reflection through the root-to-top first-row edge supplies units above every anchor below f(0). Finite anchored repetition realizes every old serial stack there. Limitness of the root then accommodates every finite tail.

This theorem concerns every cover, before minimization. It implies that all old serial values lie below the minimum root of every new multi-unit chain. No equality between that root and a supremum is asserted.

The pointwise least active cover exists by the target-to-top minimum theorem. Appending consecutive successors gives the pointwise least whole cover. Hence

\[
C(k,n)=C(k,0)+n,
\]

and C(k,n), C(l,m) compare exactly as the lexicographic keys (k,n), (l,m). At the shared boundary, the original numerical codes themselves satisfy `chainCode 1 n = serialCode 1 n`.

## 3. Source correspondence and the complete mixed quotient

The new source is the existing UnitForest constructor

`rootedSource ms n := U.rep n (.child .nil (units ms)) .nil`,

where ms is nonempty. It encloses an old forest of ordinary wrapped units in one ordinary root and then appends n leaves. Wrapper multiplicities remain in syntax but normalize out of the comparison key. Its exact source rank is

\[
t(\operatorname{rootedSource}(ms,n))
=\omega^{\varepsilon_0 |ms|}+n
=\varepsilon_0^{|ms|}+n.
\]

The encoder is `chainCode ms.length n`. Source-rank LT/LE/EQ agree with original-code value LT/LE/EQ throughout this new family. Cross-comparison with the earlier serial source family is also proved, including the shared one-unit case.

The mixed admission predicate is the exact numerical union of those two encoder images. The old serial case receives precedence at the shared one-unit boundary. Its positions are:

| Admitted family | Position |
|---|---|
| Serial k≥1, tail n | ω·(k−1)+n |
| Interacting k≥2, tail n | ω²+ω·(k−2)+n |

The implementation proves every position below ω²+ω² is represented, in addition to comparison equivalence. `mixedImageValueOrderIso` therefore identifies the whole value quotient with `Iio (ω²*2)`. `mixed_original_contract` supplies validity, original unmarked `valueIs` in an actual all-row presentation, computable comparison, and this complete quotient.

These are exact-image recognition theorems. Arbitrary unused-bit aliases outside the numerical encoder image are not silently admitted. The source class permits one enclosing ordinary root; arbitrary repeated outer rooting and arbitrary unit bodies are not part of its constructor contract.

## 4. Two complementary minimum laws

### Targets reaching the greatest point

`TargetsReachTop P d` requires, for every proper row-two edge i→j,

\[
j=d\quad\text{or}\quad jR_1d,
\]

where d is greatest. Other required first-row edges remain arbitrary. All coordinate minima are jointly attained, absolutely and above any inherited anchor.

The key semantic interpolation law is

\[
a\le b,\quad aR_2c,\quad bR_1c\ \Longrightarrow\ aR_2b.
\]

It is proved in the same admitted language, including its additive flag. The proof transfers existential-universal truth upward through row one by reflecting a one-block universal counterexample. A source-minimizing cover then attains the minimum greatest point; interpolation preserves each row-two edge at the separate coordinate minima.

The class has finite serial closure under the existing ordered-sum constructor. Every component is minimized above the preceding minimum top. The original-code adapter derives coverability from pure-R2 validity. Its bounded Boolean shape test is primitive recursive, but shape recognition alone is not an ordinal comparator.

### Crossing tails above an interior pivot

`CrossingTailTop P d` requires every proper row-two edge to end at a common pivot d, and every proper first-row edge ending after d to start at or before d. The pivot can be interior.

The tail compresses to consecutive successors:

\[
\mu(i)=\mu(d)+(i-d)\qquad(i>d).
\]

Right interval closure preserves first-row crossings from the prefix. Proper row-two target limitness allows a compressed competing cover to reflect below a supposedly minimal source. This proves joint minima, including the anchored version.

General-signature versions of both laws retain coverability explicitly. Their valid pure-R2 code instances derive it from original semantics.

## 5. Limit-row placement: internal success, joint obstruction

The literal sibling source is

`source k := .child .nil (.child .nil (.unit .nil (leaves (k+1))))`.

It begins at pEp and has exact rank

\[
t(\operatorname{source}k)=\omega^{\omega^{J(k+1,0)}}.
\]

Its proposed target has 3+k points, with proper row-two edge 1→2 and row-one edges from points 0 and 1 to every later point. Each code is valid and has a pointwise least original positive cover. Its values and source ranks have matching LT/LE/EQ inside this indexed family.

Writing μ_k for that code's minimum vector,

\[
B(k)=\mu_k(2)+k.
\]

The pivot minimum depends on k. Adding a sibling strictly raises the unit source, and, for k<l and every finite n,

\[
B(k)+n<\mu_l(1).
\]

A fixed baseline pair with appended successor points cannot represent these minima.

The decisive cross-family theorem uses

\[
X=\operatorname{rootedSource}[0,0]\,0,\qquad
Y=\operatorname{source}1.
\]

It proves

\[
t(X)=\varepsilon_0^2<t(Y)=\omega^{\omega^{J(2,0)}},
\qquad
B(1)<C(2,0).
\]

The target inequality follows by restricting a six-point chain cover to its first four points; the four-point sibling top is strictly below the chain top. `no_monotone_joint_calibration` therefore rules out even weak monotonicity for a calibration retaining both fixed assignments. The obstruction does not choose which assignment a general correspondence must replace.

The family also cannot contain its own E expansion, even up to rank equality. Literal doubling gives two repeated lower units, and

\[
t(\operatorname{source}k)
<t(E\,1\,(\operatorname{source}(k+1)))
<t(\operatorname{source}(k+1)).
\]

No sibling-family member has that intermediate rank. An E-compatible extension must represent those repeated interacting units and prove a matching target operation.

## 6. Claude's L(1) and gain-2 fronts

The successor-stem evaluator proves the positive transfinite block law

\[
\operatorname{Base}(\operatorname{Sec}_\gamma\Phi(a),
                    \operatorname{it}(\operatorname{lit}\gamma,a,g))
\]

from EpsilonBase Φ, Base Φ g, γ≥1 and a≠0. It includes successor counts and stems. The depth derivative formula retains its necessary non-limit depth hypothesis; the limit-depth case uses its separate established law.

A computable two-entry Klammersymbol readout connects the block law to actual DeepItems. The new reader nfS preserves every nfW normal form and accepts the stated same-stem successor-tail constructor. Its comparator `cmpS_rank` returns the comparison of actual literal Candidate A ranks on all admitted roots; their ranks remain below `longMinimum 1`.

A-R1031's explicit rejected call `root u₁` is now admitted, while it remains outside InW. Its comparison with `root u₀` evaluates to Ordering.lt. This proves a strict extension of the executable fragment.

The semantic block theorem is broader than the current source parser. Arbitrary mixed decreasing stem lists, general call closure and threshold/tape closure remain open. The already complete ordinal notation below L(1) is distinct from a parser for every literal Candidate A term below L(1).

A-R1029 already proves `Wd_lt_gain_two`. The remaining upper-bound input from A-R1028 is higher-type atom domination/naturality: bounds on material evaluated at PN X for `mark0_le`, `copy_le` and the uniform `reqLeaf_le` obligation. The new normal-map calculus operates on O→O and exact DeepItems values; it does not supply that changed-base transport. No new exact gain-2 value or upper bound follows here.

## 7. First-pair numerics are unconditional

Claude's A-R1032 proof from Gemini's blueprint gives

\[
(\operatorname{firstSource},\operatorname{firstTarget})
=(\varepsilon_0\omega,\varepsilon_0(\omega+1)).
\]

The three published witness modules were independently rebuilt unchanged. The integration proves

\[
V(1,n)=C(1,n)=\varepsilon_0(\omega+1)+n,
\qquad
B(0)=\varepsilon_0(\omega+1).
\]

It also instantiates every valid original pair-tail shape with its exact finite-tail numerical formula and original valueIs. All use only the pure-R2 presentation and the stated finite-code validity/shape premises.

Thus first-pair existence, both first-coordinate equalities and ordinary-wrapper calibration are closed. Higher numerical base values and general internal ancestor coordinates are not computed by this substitution.

## 8. Verification and publication

Six enforced gates audit all implementation definitions and theorems in their respective namespaces, including generated declarations and private-name normalization.

| Gate | Audited declarations | Theorem declarations | Required interfaces | Typed examples | Guarded executions |
|---|---:|---:|---:|---:|---:|
| Target-to-top minima | 45 | 38 | 25 | 16 | 5 |
| Interacting semantics/source/minima | 163 | 143 | 81 | 12 | 6 |
| Mixed effective comparison/quotient | 90 | 74 | 35 | 16 | 6 |
| Limit-row minima/code/obstruction | 150 | 119 | 71 | 29 | 0 |
| Successor-stem evaluator/reader | 87 | 61 | 30 | 1 | 4 |
| A-R1032 witness plus integration | 84 | 74 | 27 | 13 | 0 |
| **Total** | **619** | **509** | **269** | **87** | **21** |

The final row includes 77 already published A-R1032 declarations and seven new integration theorems. Counts are environment declarations, not source theorem-keyword counts.

Sixteen new implementation modules, the three unchanged A-R1032 modules, and all six gates were freshly rebuilt with pinned Lean 4.32.0-rc1. Every compiler exit was zero, without errors or warnings, and every compiled source retained its pre-build hash. The gates permit only `propext`, `Classical.choice` and `Quot.sound`. All executable results are guarded by expected messages.

The five [receipts](../../../lean/verification/results/) record exact sources, hashes, outputs, commands and dependency paths. These are focused rebuilds with unchanged cached dependencies, not a claim of a full repository build.

Publication adds only the 32 new files on top of A-R1032. All 32 published Git blob identities match the verified local contents. The original Unity checkout and upstream Lineages/calculator projects remained read-only. The branch update used an expected-parent lease and preserved concurrent published work.

## 9. Remaining concrete boundary

1. **A compatible unit/limit-row assignment.** The selected sibling and rooted encoders cannot simply be joined. Any proposed replacement must pass the proved two-source order test and represent the literal E expansions.
2. **General interacting diagrams.** Target-to-top links and crossing tails cover genuine interactions, but arbitrary cross-block edges, nested tail branches and unrestricted row-two geometry remain outside the minimum constructors.
3. **A general literal-term reader below L(1).** Retain Base information across mixed successor/limit blocks and establish call closure of the accepted source states.
4. **The gain-2 higher-type law.** Prove the named atom-domination/naturality statements over PN X before using the grammar/lift reductions for an upper bound.
5. **Programme-level completion.** Coverage of all original valid patterns, intrinsic core/coverings, WQO transport, categoricity, higher-row/arithmetic extensions and named proof-theoretic reductions remain separate obligations.

A-R1030's checked fork-plus-tail example has equal positive and exact minima; the refuted claimed gap is not used in this continuation. The new minima remain positive-cover theorems, and the new limit-row obstruction is an independently proved order reversal.
