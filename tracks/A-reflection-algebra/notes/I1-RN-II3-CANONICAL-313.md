# Original all-row II-3 at its canonical answer

2026-12-15 · Track A · Component 6 · **CALIBRATION — PROVED in Lean**

[Implementation](../../../lean/LogicUnity/CrossRepo/RnII3Canonical313.lean) ·
[Enforced audit](../../../lean/verification/i1/RnII3Canonical313Audit.lean) ·
[Build and source receipt](../../../lean/verification/results/rn-ii3-canonical-313-20261215.json) ·
[Axiom output](../../../lean/verification/results/rn-ii3-canonical-313-20261215.axioms.txt)

## Result

The original all-row statement is now proved at the canonical answer:

```lean
RnII3Canonical313.ii3_two_canonical :
  OriginalProblems.Patterns.ii3 2 (Or.inl rfl)
    (Proofs.N61.canonicalAnswer 2)
```

This uses the existing total computable Carlson comparator on **every valid
original order-two code**. No restriction to the V, W, B, C, serial, or
top-target families is imposed. The all-row language includes every row in its
elementarity definitions; ordinal addition is off, as in the frozen original
`ii3` specification.

The new `effectiveMinimaCompare_two` theorem has no outstanding supplier.
The earlier statement that the all-row language of `ii3` remained open was too
broad. The upstream higher-row conservativity bridge already removes that
obligation.

## Exact integration

For a valid code c, `RnCoreConverse313.wilken_comparison` supplies

```lean
valueIs RnWilken313.rows 2 c (RnCarlson313.value c).
```

The upstream `Proofs.N61.orderTwo_value_eq_any` identifies this unmarked
minimum with `canonicalValue 2 c`, whose definition uses the all-row canonical
presentation. Its proof uses `orderTwo_horizon_agreement`: sources of proper
higher-row edges lie beyond the entire order-two value horizon. The two-row and
all-row structures therefore agree throughout the interval needed to compare
least maxima.

Rewriting the existing `RnCarlson313.test_correct` by those value equalities
proves `test_canonical`. This yields `effectiveMinimaCompare 2`, and
`ii3_canonical_iff` gives the original statement at `canonicalAnswer 2`.

The new public interfaces are:

| Declaration | Conclusion |
|---|---|
| `value_eq_canonical` | Carlson's value equals the original all-row canonical value for every valid code. |
| `valueIs_all_rows` | That same value satisfies the all-row unmarked minimum specification. |
| `image_eq_canonicalRange` | The **complete** valid-code value image equals `canonicalRange 2`. |
| `test_canonical` | The existing total computable test compares the original canonical values on all valid input pairs. |
| `effectiveMinimaCompare_two` | Original all-row effective comparison is supplied. |
| `ii3_two_canonical` | Original `ii3 2` holds at `canonicalAnswer 2`. |
| `ii3_two_iff θ` | `ii3 2 θ` holds exactly when `θ = canonicalAnswer 2`. |
| `complete_image_iso` | The complete unmarked Carlson-value image is order-isomorphic to `Iio (canonicalAnswer 2)`. |
| `ii3_two_iff_complete_image θ` | Original `ii3 2 θ` is equivalent to an isomorphism from that complete image to `Iio θ`. |

The last equivalence records the remaining calibration contract directly.
Its reverse implication also passes through the existing
`ii3_two_of_restricted` integration endpoint.

## What remains

`canonicalAnswer 2` is defined as the order type of the **complete image of
unmarked canonical maxima**. This result does not identify it with an
independently specified ordinal notation or a separately calibrated complete
effective quotient.

The supremum of successors of the minima, `valueHorizon 2`, is a different
ordinal construction. The inspected upstream `WilkenII3Bridge` explicitly
separates equality of that horizon from the order type of the possibly sparse
image. A pointed-core bound, cofinal subset, or equality of horizons does not
supply `complete_image_iso` with an independently specified target.

For the corrected limit correspondence, this complete image is the relevant
ordered set. Any proposed identification of the first canonical value above
`RnLimitIterationCode.iterationSup` must range over every valid original
pattern. Neither the comparator nor the canonical-answer definition identifies
that value by itself.

The integration transports scalar least maxima. It does not transfer a whole
minimum vector against arbitrary signed-row competitors whose later coordinates
can leave the Carlson core. No moving-embedding correspondence, WQO theorem, or
Candidate A rank calibration follows from this scalar transfer.

## Verification

The parent Unity snapshot is
`c062796b488a40bc631af6bd3835489e2b5a3cf1`. The original Lineages source is
`e407174128c3402a5e756de92daca94259c95631`; the three inspected upstream files
byte-match that revision. All 132 selected Alexander313 source imports match
`b691bdd6d9198216f557ff0f2db351cef1cb0951` with file modes ignored.

The new module and audit were compiled with Lean 4.32.0-rc1, compiler commit
`b4812ae53eea93439ad5dce5a5c26591c31cb697`. The selected upstream
`II3Reduction`, `OrderTwoSourceBridge`, and `WilkenII3Bridge` modules were
fresh-compiled in dependency order into a separate writable artifact overlay;
the final integration build and audit imported that overlay. All five commands
exited successfully. The new source and audit are warning-free. The unchanged
upstream source bridge emits its existing unused-variable warning at line 72.

The enforced gate checks all **38 declarations, including 29 theorems**, in
the new module and the three upstream modules. The new module contributes
9 declarations and 8 theorems. Five typed examples also check the public
contracts. Every transitive axiom belongs to
`{propext, Classical.choice, Quot.sound}`; no proof gaps, new axioms, or
`native_decide` are introduced. Existing dependencies were reused; no full
Wilken notation-library rebuild was performed.
