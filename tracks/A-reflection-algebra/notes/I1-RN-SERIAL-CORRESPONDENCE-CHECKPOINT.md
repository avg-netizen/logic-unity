# I1-RN-SERIAL-CORRESPONDENCE-CHECKPOINT — serial minima and the sharp target bound

2026-12-14. Candidate A / R_n correspondence. Continues the
[original-code checkpoint](I1-RN-CODED-CORRESPONDENCE-CHECKPOINT.md).
Publication parent: `8bf36320fc4ae3d0b054ed765f10db8a9334d1f9`, preserving
the concurrent A-R1024 notation, A-R1025 calibration, and A-R1026 comparison
results. Verification began at `0458d740`; the remote advance was inspected
before publication and its programme entry was merged.

## Completed components

| Task | General result | Completed memo |
|---|---|---|
| Anchored and serial minima | Every coverable finite serial composition of nonempty common-top blocks has a unique pointwise least positive cover; the complete vector follows an anchored constructor law | [Serial minima](I1-RN-SERIAL-MINIMA.md) |
| Sharp first-target lower bound | Every proper pure-R₂ pair has source at least ε₀·ω and target at least ε₀·(ω+1); every source into a minimum target leaves a full ε₀ tail | [Sharp target bound](I1-RN-SHARP-TARGET-BOUND.md) |

## 1. A compositional minimum law

For a finite positive diagram P and anchor a, `minimumAbove rows P a`
minimizes each coordinate among positive covers lying strictly above a.
The anchor is preserved as a parameter by finite-diagram reflection.
Consequently the common-top minimum theorem holds relative to every anchor
for which a cover exists.

`sumPat P Q` concatenates the finite carriers and keeps the required
relations of both blocks. It introduces no cross-block resemblance
requirements. Every cover must nevertheless place the entire first block
before the second. If d is the greatest point of P, then

```text
minimumMap (sumPat P Q)
  = joinMap (minimumMap P) (minimumAbove Q (minimumMap P d)).
```

The theorem applies to arbitrary finite serial composites of common-top
blocks, with arbitrary row-one constraints inside each block and arbitrarily
many distinct proper row-two targets. It proves simultaneous attainment of
all coordinates, hence uniqueness of the pointwise least positive cover.
The prior finite free-tail theorem applies to each such composite.

The semantic assumptions are a presentation admitting rows 1 and 2 and
coverability. Richer admitted signatures and additive presentations are
allowed. The construction concerns positive covers; it does not determine
negative atoms, cross-block resemblance interactions, or arbitrary limit
rows. Both minimum definitions remain noncomputable ordinal definitions.

## 2. Numerical calibration

In every pure-R₂ presentation,

```text
a < b and rows 2 a b  imply
  ε₀·ω ≤ a and ε₀·(ω+1) ≤ b.
```

At a minimum proper target b, every proper source a satisfies a+ε₀≤b.
The proof uses arbitrary late first-row chains at b, reached-tail locality
strictly below b, and the cofinal ε₀ weights of nested chain forests.
It does not identify the calculator's arithmetic relation globally with
semantic pure R₁.

The original `RnTopPoint.LeastPair` numerical lower-bound predicate is now
a consequence of `presents (·≤2) false rows`. Its name does not assert an
actual pair. The remaining witness is

```lean
rows 2 (ε₀ * ω) (ε₀ * ω + ε₀)
```

If supplied, it identifies both canonical first coordinates and calibrates
the ordinary Candidate A wrapper family, with no independent lower-bound
or ancestor supplier left.

## 3. The strengthened gap

Every coverable finite positive diagram designated at its greatest point
has least maximum below ε₀ or at least ε₀·(ω+1). Thus

```text
[ε₀, ε₀·(ω+1))
```

contains no such least maximum. In particular every ε₀·ω+δ with δ<ε₀ is
excluded. The high case is equivalent to a proper required row-two edge.
These statements concern least maxima and do not exclude those ordinals
as internal coordinates of realizations.

## 4. Verification

| Gate | Audited declarations | Required interfaces | Typed examples |
|---|---:|---:|---:|
| `RnSerialMinimaAudit` | 41 | 31 | 12 |
| `RnSharpTargetAudit` | 20 | 18 | 10 |
| Total | 61 | 49 | 22 |

Both modules and both gates were independently freshly rebuilt with Lean
4.32.0-rc1, without errors or warnings. Transitive dependencies use only
`propext`, `Classical.choice`, and `Quot.sound`. No proof holes,
`native_decide`, or new axioms occur. The receipts include frozen source
hashes and exact reproduction commands:

* [Serial receipt](../../../lean/verification/results/rn-serial-minima-20261214.json).
* [Sharp-target receipt](../../../lean/verification/results/rn-sharp-target-20261214.json).

These are focused rebuilds using existing dependency caches, not a
full-project rebuild. All twenty preceding R_n source files in the local
continuation were matched to their current remote Git blob hashes. The
local programme matched the previous published checkpoint exactly; the
remote A-R1024, A-R1025, and A-R1026 additions were retained before updating it.
No checkout was reset or cleaned and no upstream cache symlink was written.

## 5. Remaining boundary

The [full assessment](I1-RN-FULL-CORRESPONDENCE-ASSESSMENT.md) remains the
completion contract. The completed tasks advance the constructor and
calibration obligations. They do not themselves provide a general
Candidate A encoder or ordinal comparator, full original-code coverage,
exact signed constructor semantics, intrinsic core extraction, a covering
WQO transfer, or named proof-theoretic reductions. The actual first-pair
witness, first-source equality, individual ancestor minima, and general
limit-row placement remain open.
