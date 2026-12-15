# I-1 / R_n — The sharp first-target lower bound

Date: 2026-12-14. Status: completed and kernel-checked.
Component: Candidate A / pure-R₂ calibration, supporting the correspondence.

## Theorems and exact hypotheses

For every `rows : Rows` with
`presents (· ≤ 2) false rows`, every proper pair `a < b` with
`rows 2 a b` satisfies

\[
  \varepsilon_0\cdot\omega\le a,
  \qquad \varepsilon_0\cdot(\omega+1)\le b.
\]

The source inequality is the earlier `RnSharpSourceBound` result. The target
inequality is new. It closes the sharp **lower-bound** obligation. Neither
inequality asserts equality or provides a pair at the proposed coordinates.

The structural result is stronger than the numerical substitution: if `b`
is a least proper second-row target and `a <₂ b`, then

\[
  a+\varepsilon_0\le b.
\]

Here leastness means `PairTargetsAbove rows b`, quantified over all proper
row-two pairs. It does not require that `a` be the least source. In particular,
when some proper pair exists,

\[
  \operatorname{firstSource}(rows)+\varepsilon_0
  \le \operatorname{firstTarget}(rows).
\]

There is no independent ancestor supplier, low-realization supplier, numerical
first-pair classification, or global identification with the calculator's
arithmetic relation among the hypotheses.

## Proof and dependency boundary

1. The nested chain forest with `n` vertices has weight
   `(fun α => ω^α)^[n] 0`. These weights are cofinal in ε₀ by Mathlib's
   `lt_epsilon_zero` characterization.
2. A strictly increasing semantic pure-R₁ chain realizes that nested forest.
   The existing `bridge_level1_semantic` minimum-extent theorem therefore
   prevents a single bound below ε₀ from containing chains of every finite
   length. All labels are positive, as required by its cut at zero. The
   arithmetic/semantic bridge is used only below a normal notation, where
   `realizes_iff_R1` is proved.
3. Upstream `Proofs.N61.higher_target_late_chains` says that every proper
   higher target contains arbitrarily long first-row chains above every cut.
   This is a two-block formula transfer, not an assertion that incoming
   predecessors are cofinal at the target.
4. Before a least proper row-two target `b`, row two is diagonal. The
   reached-tail locality theorem from `RnSharpSourceBound` identifies the
   first row on the positive offsets of a reached tail with semantic pure R₁.
   Apply it with root `a` and with **targets strictly below `b`**. The relation
   at `b` itself is not included, because the proper pair already ends there.
5. If `b < a+ε₀`, the late chains above `a` translate to positive semantic
   pure-R₁ chains below `b-a < ε₀`, contradicting step 2. Thus `a+ε₀ ≤ b`.
6. The simultaneous first-pair minima and the proved source bound give
   `ε₀·ω+ε₀ ≤ firstTarget rows`. Every other proper target is at least this
   minimum. Ordinal right distributivity gives `ε₀·(ω+1)`.

All upstream Lineages and calculator files remain unchanged. The new module
imports `RnSharpSourceBound` and `Proofs.N61.PureHigherTargetWidth`.

## Consequences for the correspondence

The historical lower-bound supplier `RnTopPoint.LeastPair rows` is now
`leastPair_of_presents hR`. Despite its name, that predicate means only the
pair-coordinate lower bounds; it does not assert that the bounds are attained.

For every coverable positive finite diagram `P`, designated at its greatest
point `d`,

\[
  \operatorname{leastVal}(rows,P,d)<\varepsilon_0
  \quad\text{or}\quad
  \varepsilon_0\cdot(\omega+1)\le\operatorname{leastVal}(rows,P,d).
\]

The high case is equivalent to the presence of a proper required row-two edge.
Consequently every `ε₀·ω+δ`, `δ<ε₀`, is excluded as a least maximum, extending
both the previous finite-offset exclusion and the previous gap ending at
`ε₀·ω+ω`. This gap concerns least maxima; it imposes no blanket prohibition
on those ordinals as internal coordinates of realizations.

An actual witness
`rows 2 (ε₀·ω) (ε₀·ω+ε₀)` would now identify both canonical first coordinates
and calibrate every existing finite ordinary Candidate A wrapper. The
conditional interfaces record that implication with the witness still
explicit. No additional lower-bound or ancestor premise remains in them.

## Public interfaces

Source: `lean/LogicUnity/CrossRepo/RnSharpTargetBound.lean`.
Namespace: `LogicUnity.CrossRepo.RnSharpTargetBound`.

| Interface | Result |
|---|---|
| `chainForest_weight` | Chain weights are finite ω-power iterates. |
| `chainForest_realizes_of_chain` | Increasing semantic row-one chains realize their nested forests. |
| `no_unbounded_pureR1_chains_below_epsilon` | No uniform sub-ε₀ bound contains positive chains of every length. |
| `rowOne_chain_all` | Adjacent first-row edges entail every forward edge. |
| `first_row_tail_before_minimal_target` | Positive tail offsets agree with semantic pure R₁ strictly before a least row-two target. |
| `source_add_epsilon_le_minimal_target` | Every source into a minimum target leaves an ε₀ tail. |
| `firstSource_add_epsilon_le_firstTarget` | Canonical first coordinates obey that separation. |
| `second_target_ge_epsilon_mul_omega_add_epsilon` | Every proper target is at least ε₀·ω+ε₀. |
| `second_target_ge_epsilon_mul_omega_succ` | The same bound written ε₀·(ω+1). |
| `pairTargets_epsilon_mul_omega_succ` | Supplier interface for every proper target. |
| `leastPair_of_presents` | Discharges the original `RnTopPoint.LeastPair` supplier. |
| `firstTarget_ge_epsilon_mul_omega_succ` | Canonical target lower bound, given existence of some proper pair. |
| `firstPair_eq_of_numerical_witness` | Exact first coordinates conditional on the proposed actual pair. |
| `unit_wrapping_calibration_of_numerical_witness` | Candidate A wrapper calibration with only the proposed pair left as a numerical premise. |
| `epsilon_le_sharp_target` | Arithmetic threshold comparison. |
| `epsilon_mul_omega_succ_gap` | Unconditional least-maximum gap [ε₀, ε₀·(ω+1)). |
| `high_extent_iff_strictSecond_at_sharp_target` | Sharp high-side classification by a proper required row-two edge. |
| `epsilon_mul_omega_tail_extents_excluded` | Excludes all sub-ε₀ offsets above ε₀·ω as least maxima. |

## Verification

The module and `lean/verification/i1/RnSharpTargetAudit.lean` compile with
`/tmp/logic-unity-rn-toolchain-20261214/bin/lean` against the isolated build
overlay. The audit checks all **20 theorem declarations** in the task namespace,
including **18 required interfaces**, and **10 typed examples** preserving the
stated hypotheses. Transitive dependencies use only `propext`,
`Classical.choice`, and `Quot.sound`. No new axioms, proof holes, or
`native_decide` are used. This is a focused rebuild, not a full-project build.
The independent frozen rebuild, source hashes, and commands are recorded in
`lean/verification/results/rn-sharp-target-20261214.json`.

## Remaining obligation

The unresolved numerical statement is the **actual pair witness**

```lean
rows 2 (ε₀ * ω) (ε₀ * ω + ε₀)
```

under `presents (· ≤ 2) false rows`. The module does not prove it, nor does it
prove first-source equality independently. It does not compute individual
ancestor minima, compare arbitrary original pattern codes, or supply a general
Candidate A limit-row encoder. The completed lower bounds remove one
independent numerical premise from those tasks without closing II-3 or the
full I-1 programme.

> [!note] Addendum (2026-12-14 late evening, Claude main thread)
> The actual pair witness above is now proved unconditionally:
> `RnFirstPairWitness.firstPair_witness_of_presents`, with corollaries
> `firstPair_eq_of_presents` and `unit_wrapping_calibration_unconditional`
> (A-R1032; standard axioms). The text above is left as written.
