# I1-RN-SHARP-SOURCE-BOUND — the epsilon-block lower bound

2026-12-14. Completed numerical continuation.
Source: [RnSharpSourceBound.lean](../../../lean/LogicUnity/CrossRepo/RnSharpSourceBound.lean).
Continues [I1-RN-EPSILON-LOWER-BOUND.md](I1-RN-EPSILON-LOWER-BOUND.md).

## 1. Result

Every proper pair a <₂ b in a pure-R₂ presentation satisfies

```
ε₀·ω ≤ a;
ε₀·ω + ω ≤ b.
```

The first inequality reaches the proposed first source as a lower bound.
It does not prove existence of a pair at that source, or identify the
source minimum by equality.

Consequently every coverable finite positive diagram with a designated
greatest point has least maximum either below ε₀ or at least ε₀·ω+ω:

```
leastVal rows P d < ε₀
  ∨ ε₀·ω + ω ≤ leastVal rows P d.
```

The unconditional excluded interval is now

```
[ε₀, ε₀·ω + ω).
```

In particular, the earlier ε₀·ω extent probe and every finite successor
ε₀·ω+m are excluded without a numerical first-pair supplier.

The exact first target ε₀·(ω+1) and actual pair existence at the proposed
coordinates remain open in this continuation.

## 2. Reached-tail locality for finite pure signatures

The upstream theorem `Proofs.N61.interior_first_row_agreement` in
`PureTailLocality.lean` fixes three admitted rows. The new module adapts
its finite-copy proof to any finite signature `(· ≤ n)`, n≥1.

Let R present this nonadditive signature, let S present pure R₁, and suppose

- the root L reaches L+τ in row one;
- every admitted row k with 2≤k≤n is equality whenever its target y
  satisfies L<y≤L+τ, with its source x unrestricted.

Then for c≤τ and every a>0,

```
R 1 (L+a) (L+c) ↔ S 1 a c.
```

The right endpoint c=τ is included. The root offset a=0 is excluded:
L can reach its whole tail, whereas zero in the pure-R₁ structure has
only its diagonal row-one edge.

The proof transports finite copies in both directions and inducts on
the offset target. A forward copy includes L so that its image fixes L
and subtraction recovers the offsets. The reverse copy fixes the part
below L, uses the pure-R₁ copy above L, and preserves crossing row-one
relations through the reached-root law. Diagonal higher rows preserve
equality. No arithmetic-addition atoms are present.

The theorem is explicitly restricted to finite pure signatures. No
arbitrary unbounded signature or additive-tail locality is asserted.

## 3. Cofinal incoming predecessors translate to offsets

Under the same locality hypotheses, cofinal incoming row-one predecessors
at c translate to cofinal incoming pure-R₁ predecessors at c−L.

For any p<c−L, choose an incoming predecessor x above L+p. It lies
strictly above L, so x−L is positive. The ordinal identities

```
L + (c−L) = c;
L + (x−L) = x
```

and strict monotonicity of addition in the right argument show

```
p < x−L < c−L.
```

Closed-endpoint locality sends R₁(x,c) to S₁(x−L,c−L). This avoids
replacing a closed endpoint by a merely open initial agreement.

## 4. The pure-R₁ obstruction below ε₀·ω

The elementary finite-block lemma states that for any δ and any
0<c<δ·ω there is a p<c with c≤p+δ. It is proved by induction on a finite
multiplier bounding c. At a block boundary, the preceding block supplies p.

Suppose 0<c<ε₀·ω had cofinally many semantic pure-R₁ predecessors.
Choose p<c with c≤p+ε₀, then a reaching predecessor L with p<L<c.
The tail length q=c−L satisfies

```
0 < q ≤ ε₀.
```

Apply the locality theorem to pure R₁ itself, where the higher-row
diagonal guard is vacuous. The cofinal predecessors translate to cofinal
incoming pure-R₁ predecessors at q, contradicting the previously proved
endpoint-inclusive obstruction for 0<q≤ε₀.

This proves

```
0<c<ε₀·ω
  → ¬ ∀p<c, ∃x<c, p<x ∧ PureR1.R1 x c.
```

The argument uses the semantic pure-R₁ relation throughout. It does not
identify the normal-note arithmetic calculator with that relation outside
its represented range and does not assume epsilon-periodicity.

## 5. From pure R₁ to all proper pure-R₂ pairs

Induct on a hypothetical proper source a<ε₀·ω. The induction hypothesis
excludes every smaller proper source, so every proper second-row target
is at least a. The existing closed initial-reduct theorem therefore
identifies row one through a with semantic pure R₁.

Higher reflection gives cofinally many incoming row-one predecessors at a.
The new obstruction contradicts them. Thus every proper pure-R₂ source
satisfies ε₀·ω≤a.

The proof applies directly to all proper pairs by source induction.
The canonical first-pair theorem is needed only for the two final
corollaries giving bounds on `firstSource` and `firstTarget`.

The target of any proper admitted row of level at least two is a limit,
by the existing `strict_higher_row_target_isLimit` theorem. Hence ω divides
b. Since ε₀·ω≤a<b, principal rounding gives ε₀·ω+ω≤b.

## 6. Least extents and calibration

The new target bound supplies `PairTargetsAbove rows (ε₀·ω+ω)`.
The existing general gap and classification theorems then give

```
ε₀·ω+ω ≤ leastVal rows P d
  ↔ some positive row-two constraint in P is proper.
```

Coverability and a greatest designated point remain explicit.
The low-side classification, already proved, remains the absence of
proper positive second-row constraints.

For every natural m, ε₀·ω+m lies inside the new excluded interval.
This discharges the former numerical premise for the ε₀·ω extent probe.

These results concern least maxima of positive diagrams. They do not
exclude ε₀·ω as an internal coordinate of an isominimal realization.
They do not prove a general transformed rank/extent comparison, nor
identify the target operation for a limit row.

## 7. Public interfaces and verification

The module supplies 17 theorem declarations:

- Finite-signature locality: `local_first_from_actual_finite`,
  `local_first_to_actual_finite`, `interior_first_row_agreement_finite`.
- Translation and arithmetic: `cofinal_predecessors_shift`,
  `exists_preceding_block`.
- Semantic obstruction:
  `no_cofinal_pureR1_predecessors_of_lt_epsilon_mul_omega`.
- Pair bounds: `second_source_ge_epsilon_mul_omega`,
  `second_target_ge_epsilon_mul_omega_add_omega`,
  `pairTargets_epsilon_mul_omega_add_omega`.
- Threshold lemmas: `epsilon_le_epsilon_mul_omega`,
  `epsilon_le_gap_threshold`.
- Extents: `epsilon_mul_omega_gap`,
  `high_extent_iff_strictSecond_at_epsilon_mul_omega`,
  `epsilon_mul_omega_finite_extents_excluded`,
  `epsilon_mul_omega_extent_excluded`.
- Canonical bounds: `firstSource_ge_epsilon_mul_omega`,
  `firstTarget_ge_epsilon_mul_omega_add_omega`.

The complete module compiles with Lean 4.32.0-rc1, using the existing
dependency overlay, without errors or warnings. Six displayed transitive
axiom checks use only `propext`, `Classical.choice`, and `Quot.sound`.
The [dedicated gate](../../../lean/verification/i1/RnSharpSourceAudit.lean)
checks 10 typed examples and 17 required interfaces, and audits 19 theorem
declarations including generated declarations. Its fresh module and gate
rebuilds completed without warnings or errors. The
[receipt](../../../lean/verification/results/rn-sharp-source-20261214.json)
records the frozen source hash and reproduction commands. No upstream file
was modified.
