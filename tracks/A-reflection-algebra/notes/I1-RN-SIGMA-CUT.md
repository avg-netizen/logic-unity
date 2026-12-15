# The complete canonical-value cut at sigma

2026-12-15 · Track A · Original pure order-two patterns · **PROVED in Lean**

Base: `c062796b488a40bc631af6bd3835489e2b5a3cf1` (A-R1043). The previously untracked hard-wall, revlex and unconditional TopPoint slices were committed by their active author during this continuation. Their source files were preserved. The hard-wall and revlex modules were independently rebuilt and audited here.

## Main result: C(2,0) is not the first value above sigma

Let `sigma = RnLimitIterationCode.iterationSup = sup_n B(n)`. Define the original five-point code P5 by

- carrier `{0,1,2,3,4}`;
- row one: `i <= j`;
- row two: `i = j` or `(i = 1 and j = 2)`.

Its value `v5 = canonicalValue 2 P5` satisfies

\[
\boxed{\sigma < v_5 < C(2,0).}
\]

[Implementation](../../../lean/LogicUnity/CrossRepo/RnSigmaIntervening.lean): `code_pattern`, `value_spec`, `value_attained`, `value_le`, `intervening_value`, `chain_value_not_least`.

These are statements about a valid original finite code and its attained unmarked scalar minimum. They do not infer a simultaneous coordinatewise minimum vector. The generic semantic theorems assume only `presents (fun k => k <= 2) false rows`. The parameter-free `RnCanonicalValueLimit.canonical_intervening` places the same witness in the complete original canonical image.

### Why the five points suffice

Take any cover `f` of P5. The proper row-one edge from `f(3)` to `f(4)` makes `f(3)` a successor-limit ordinal, by `Proofs.N61.strict_row_source_isLimit`. The points `f(0) < f(1) < f(2) < f(3)`, the proper row-two pair `f(1) R2 f(2)`, and the row-one edges from `f(0)` and `f(1)` to `f(3)` satisfy the existing `cov_of_pair_reaching_limit` theorem.

This realizes every finite sibling diagram while keeping its unit source at `f(1)`. Existing minimum-source bounds give the stronger uniform statement

\[
B(n)+m < f(1) \quad(n,m\in\mathbb N).
\]

Hence `sigma <= f(1) < f(4)`. Applying this to an optimal cover proves `sigma < v5`.

An optimal cover of the six-point code `chainCode 2 0` restricts to a cover of P5 on its first five points. Scalar minimality gives `v5 <= f(4) < f(5) = C(2,0)`. This is a counterexample in the full valid-code domain; comparisons among the V/W/B/C families are not the exclusion argument.

## The raw limit remains excluded

A-R1043 proves `RnHardWallSigma.iterationSup_not_valueIs`: no valid finite pure order-two code has value sigma. The general hard-wall theorem permits any presenting language, pure or additive, provided row one and every row from one through the code's order are allowed. The sigma specialization needs only a pure presentation of rows at most two and validity of the code.

`no_E_continuous_value` retains the actual assignments `H(U.t(repeated 0 n)) = B(n)`. Requiring the raw ordinal E-supremum equation at `source 1` then forces sigma, which is not a finite-code value. The new intervening code does not repair this impossible raw-continuity requirement.

## The complete-image index law

[Implementation](../../../lean/LogicUnity/CrossRepo/RnCanonicalValueLimit.lean) uses the existing full image

\[
\mathcal V_2=\{\operatorname{canonicalValue}(2,c):\operatorname{pattern}(2,c)\}
\]

and its established order isomorphism `canonicalAnswer_iso 2` with `Iio (canonicalAnswer 2)`. Write `iota(v)` for the resulting ordinal index of a value in this complete image.

The following are now proved:

1. **Complete-cut cofinality.** For every `v` in the complete image, `v < sigma` if and only if `v < B(n)` for some n. This includes every valid original pattern, not only a selected family.
2. **Nonattainment.** `sigma` is not in the complete image.
3. **A least value above the cut.** There is a least `nu` in the complete image strictly above sigma, with
   \[
   \sigma < \nu \le v_5 < C(2,0).
   \]
4. **Its exact index law.**
   \[
   \iota(\nu)=\sup_n\iota(B(n))
      =\sup_m\iota(B(2^{m+1}-1)).
   \]

The last subsequence is the existing literal E-index sequence of `source 1`. The law concerns the complete-image index and the least value above the cut. It does not yet identify that value with a specific code or establish a correspondence for arbitrary Candidate A sources.

The general theorem `valueIndex_least_above_iSup` proves the index law for any sequence in a complete canonical image whose raw supremum is missing, whenever a least image point above that supremum exists. No monotonicity premise is necessary for this abstract form. The B sequence additionally has strictly increasing indices, and `E_index_iSup` proves cofinality of its powers-of-two subsequence.

## Original all-row II-3

The [short integration](I1-RN-II3-CANONICAL-313.md) proves `effectiveMinimaCompare_two`, `ii3_two_canonical`, equality of the complete images, and `ii3_two_iff`: original all-row II-3 at an ordinal theta is equivalent to `theta = canonicalAnswer 2`. The existing signed comparator and the existing upstream source bridge supply this result; no replacement comparator was constructed.

An independent ordinal identification of `canonicalAnswer 2` remains open. A pointed-core bound, an equality of value horizons, or a cofinal subset does not identify the order type of the complete set of unmarked maxima. The scalar transfer also does not establish global coordinatewise leastness against signed competitors extending above `coreBound`.

## Verification

Focused fresh source compilations and enforced transitive-axiom gates passed with Lean `4.32.0-rc1`, compiler `b4812ae53eea93439ad5dce5a5c26591c31cb697`. The nine audited source modules contain 164 declarations, including 133 theorem declarations and generated helpers; the three new contract gates contain 16 typed examples. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No proof gaps, new axioms or native decision substitutes were introduced.

| Receipt | Scope |
|---|---|
| [Baseline](../../../lean/verification/results/rn-boundary-baseline-20261215.json) | Fresh HardWall, Sigma and RevLex source builds; 65 declarations / 54 theorems |
| [Original II-3](../../../lean/verification/results/rn-ii3-canonical-313-20261215.json) | Three fresh upstream source modules and the new integration; 38 declarations / 29 theorems |
| [Intervening code](../../../lean/verification/results/rn-sigma-intervening-20261215.json) | New code, scalar minimum and strict bounds; 44 declarations / 35 theorems |
| [Canonical index](../../../lean/verification/results/rn-canonical-value-limit-20261215.json) | Full-image cut and index law; 17 declarations / 15 theorems |

The selected Lineages sources match `e407174128c3402a5e756de92daca94259c95631`; all 132 selected Alexander sources match `b691bdd6d9198216f557ff0f2db351cef1cb0951`; Mathlib is `360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`. Other compiled dependencies were reused. No full Wilken-library build was needed. New sources and gates build without warnings; the unchanged upstream source bridge retains one unused-variable warning.

The device exposes the live repository read-only. Verification used a writable snapshot of the exact parent, an official matching compiler, and existing dependency artifacts. Publication uses the authorized GitHub connector with a checked parent revision. Concurrent commit `611346496f7f0c8cb362230122eff09855890627` (A-R1044) adds the relative-reader obstruction in separate files and is preserved as the publication parent; it changes no imported source used by these proofs. Existing local work and paused harnesses are preserved.

## The next precise lemma

The equality `nu = v5` is **not proved**. The next identification target is

```text
For every c, pattern 2 c and sigma < canonicalValue 2 c
imply v5 <= canonicalValue 2 c.
```

Proving this identifies the next value; refuting it requires another original valid code with value strictly between sigma and v5. A Candidate A encoder for the next limit source must then be checked against the index law and the actual constructor/call laws. The raw-ordinal E-continuity search is closed negatively.
