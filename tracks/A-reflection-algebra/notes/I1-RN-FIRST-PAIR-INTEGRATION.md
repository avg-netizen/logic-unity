# I-1: integrating the unconditional first pure-R2 pair

2026-12-14. Integration of Claude's A-R1032 proof from Gemini's first-pair blueprint, published at [4692650](https://github.com/avg-netizen/logic-unity/commit/46926501b0f3bb0ab4847d4fad5cd0c9be2b6711).

## The numerical obligation is closed

A-R1032 proves, under only a pure-R2 presentation,

\[
\operatorname{firstSource}=\varepsilon_0\omega,\qquad
\operatorname{firstTarget}=\varepsilon_0(\omega+1).
\]

The proof supplies the pair itself, including the Sigma-2 equivalence between the initial segments at \(\varepsilon_0\omega\) and \(\varepsilon_0\omega+\varepsilon_0\). Together with the already proved sharp lower bounds, this identifies both minima. The previous sharp-target note's remaining existence/equality obligation is therefore discharged.

The published support laws include epsilon-zero universality for pure R1, finite epsilon-block reach and crossing laws, and their omega-block versions. These are semantic pure-order laws. They are not being generalized here to arbitrary additive signatures.

A-R1032 also proves the unconditional ordinary-wrapper calibration: every finite ordinary wrapper around the first Candidate A unit has source rank epsilon-zero, satisfies the existing NoEmptyUnit condition, and has least positive-cover maximum \(\varepsilon_0\omega+\varepsilon_0\). The current integration does not reattribute those proofs.

## Seven integration interfaces

The new module is `lean/LogicUnity/CrossRepo/RnFirstPairIntegration.lean`. Every theorem retains `presents (· ≤ 2) false rows`. The integration introduces no numerical or pair-existence premise.

| Interface | Exact result |
|---|---|
| `serial_one_value` | \(V(1,n)=\varepsilon_0(\omega+1)+n\) |
| `interacting_one_value` | \(C(1,n)=\varepsilon_0(\omega+1)+n\) |
| `limit_sibling_zero_value` | The sibling-family baseline is \(\varepsilon_0(\omega+1)\) |
| `pairTail_value` | For every valid original code with `PairTailShape c s`, its original unmarked canonical value is \(\varepsilon_0(\omega+1)+(\operatorname{size}(c)-(s+2))\) |
| `pairTail_valueIs` | The same numerical formula satisfies the original `valueIs` specification |
| `interacting_value_above_first_target` | Every interacting chain with at least two units has value strictly above \(\varepsilon_0(\omega+1)\) |
| `limit_sibling_value_above_first_target` | Every positive-index sibling code has value strictly above \(\varepsilon_0(\omega+1)\) |

The last two statements are lower bounds, not closed formulas for higher values. The stronger interacting theorem separately places every old serial value below the minimum root of every chain with at least two units.

The existing serial notation \(T_1=\operatorname{firstTarget}\) now has the numerical interpretation \(T_1=\varepsilon_0(\omega+1)\). The formulas \(V(k,n)=T_k+n\) for higher k retain their semantic \(T_k\); no numerical identification of those higher base values follows merely by substituting \(T_1\).

The least-maximum gap remains \([\varepsilon_0,\varepsilon_0(\omega+1))\), with its upper endpoint now attained. That gap concerns the least maximum of a finite positive image, not the exclusion of internal coordinates.

## Integration does not repair the limit-row compatibility failure

The source-rank/target-value reversal between `rootedSource [0,0] 0` and `RnLimitRowCode.source 1` is independent of any numerical first-pair calculation. The new exact baseline neither removes that reversal nor chooses which fixed encoder should be changed. The [limit-row memo](I1-RN-LIMIT-ROW-PLACEMENT.md) records the precise no-monotone-joint-calibration theorem.

## Verification

The three published witness sources were fetched at the exact A-R1032 commit and checked against their Git blob identities before materialization. All three and the new integration module were rebuilt with the pinned Lean 4.32.0-rc1 toolchain in the fresh boundary overlay. The new gate `lean/verification/i1/RnFirstPairIntegrationAudit.lean` then passed without errors or warnings.

The gate exhaustively checks both implementation namespaces, including private-name normalization. It audits 84 definitions and theorems: 77 published witness declarations and seven new integration theorems. Of these, 74 are theorem declarations, including generated declarations. It enforces 27 named interfaces and contains 13 typed examples.

The examples include the actual row-two witness, both first-coordinate equalities, unconditional ordinary wrappers, pure-R1 epsilon reach, the Sigma-2 equivalence, and all seven integration formulas. Every audited transitive axiom is among `propext`, `Classical.choice`, and `Quot.sound`. No proof placeholder, native decision shortcut, or new axiom is admitted.

The persistent [verification receipt](../../../lean/verification/results/rn-first-pair-integration-20261214.json) records source hashes, final compiler outputs, source-unchanged checks, the pinned compiler, exact origin commit, and reproduction commands. The original A-R1032 files remain unchanged.
