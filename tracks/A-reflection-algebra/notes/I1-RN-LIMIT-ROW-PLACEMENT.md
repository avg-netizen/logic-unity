# I-1 R_n checkpoint — limit-row siblings, joint minima, and cross-family incompatibility

2026-12-14. Completed Lean checkpoint.

## Result and scope

Finite limit-row siblings attached to a unit's source admit a precise positive-cover
constructor and simultaneous coordinate minima. The actual UnitForest source family
and these original pattern-2 codes have matching LT/LE/EQ comparisons within the
family. Their first value is the established symbolic first pair target.

The proposed combination with the independently calibrated fully saturated
cross-block chain rule fails. Lean proves a concrete rank reversal:

```text
rank(rootedSource [0,0] 0) < rank(limit-row source 1)
value(siblingCode 1)      < value(chainCode 2 0).
```

Consequently no monotone ordinal calibration can respect both fixed assignments.
The theorem identifies a compatibility failure between these two encoders; it does
not select which assignment a general correspondence should replace. Neither
restricted comparison theorem is a global unit-constructor theorem.

A separate exact source obstruction shows why this one-unit sibling family cannot
supply its own E expansion domain: the first doubling expansion has a rank strictly
between two adjacent family ranks and is not equal in rank to any family member.

## Files

- `lean/LogicUnity/CrossRepo/RnLimitRowMinima.lean`
- `lean/LogicUnity/CrossRepo/RnLimitRowCode.lean`
- `lean/LogicUnity/CrossRepo/RnLimitRowCompatibility.lean`
- `lean/LogicUnity/CrossRepo/RnLimitRowAudit.lean`
- This completed memo.

The generic minima result imports the existing serial/finite-reflection calculus.
The concrete code result uses the actual UnitForest constructors and original
`encodeMatrix` / `canonicalValue 2` interfaces. The compatibility result imports
`RnCrossBlockSource`; no earlier module is changed.

## 1. General crossing-tail minimum theorem

For a finite positive diagram P and pivot d, `CrossingTailTop P d` requires:

1. Every proper required row-two edge ends at d.
2. A proper required row-one edge ending after d starts at or before d.

Thus the tail is an antichain of required forward edges. Arbitrary row-one edges
from the prefix may cross the unit and reach the tail. A source at d itself is
also permitted. Backward requirements are ruled out by coverability, rather than
silently omitted from the definition.

Given a cover f, `truncateTail d f` retains every coordinate at or before d and
places later coordinates at

```text
f(d) + (i-d).
```

The finite spacing bound for a strictly increasing map gives this truncated
coordinate at most f(i). Right convexity of row one preserves all crossing
requirements. Proper row-two edges retain both coordinates. Anchors remain below
every coordinate.

To prove joint attainment, choose a cover f minimizing a proper row-two source i.
If f(d) exceeded the pivot minimum, choose another cover g attaining that lower
pivot and truncate its tail. The proper row-two target f(d) is a limit ordinal,
so every finite successor of g(d) is strictly below f(d). The whole truncated
cover therefore reflects below f(i), contradicting the source minimum.

This proves, for any `presents allowed additive rows` admitting rows one and two:

```lean
isLeast_of_crossingTailTop
isLeastAbove_of_crossingTailTop
minimumMap_tail_eq
minimumAbove_tail_eq
```

The generic theorems explicitly retain coverability. The concrete sibling codes
below discharge it from their original pattern validity and the pure-R2
presentation. No independent ancestor, unbounded-pair, or numerical supplier is
assumed.

## 2. Actual source family and original target codes

The source definitions are literal UnitForest terms:

```lean
leaves n := U.rep n .nil .nil
source k := .child .nil (.child .nil (.unit .nil (leaves (k+1))))
```

In particular, `source 0 = pEp`. All sources satisfy `NoEmptyUnit`.
The checked value and rank formula is

```text
t(source k) = omega ^ (omega ^ J(k+1,0)).
```

Strict increase follows from strict increase of J in its index and normality of
omega-power. No identification of J(2,0) with a named epsilon number is required.

The original code `siblingCode k` has 3+k points. On its carrier:

```lean
first i j  := i ≤ j ∧ (i = j ∨ i ≤ 1)
second i j := i = j ∨ i = 1 ∧ j = 2
```

Point 0 is the ordinary ancestor, point 1 the unit source, point 2 the unit target,
and the last k points are limit-row siblings attached to point 1. The required
row-one relations are saturated under their forced transitive/right-convex
consequences.

| k | Required proper shape | Checked baseline |
|---|---|---|
| 0 | r reaches c and b; c has the row-two edge to b | The established one-ancestor first-pair pattern K |
| 1 | K plus t>b with c reaching t | The source-placement candidate A_c |
| any k | K plus k trailing row-one leaves under c | A CrossingTailTop block with pivot b |

`siblingCode_pattern` proves the actual original pattern axioms for every k.
`original_isLeast` supplies a pointwise least actual original cover of every
code, not just a minimum for an auxiliary relation.

Writing mu_k for the joint minimum vector and V(k) for the original unmarked
canonical value:

```text
V(k) = mu_k(2) + k.
V(0) = firstTarget rows.
k<l  iff  rank(source k)<rank(source l)  iff  V(k)<V(l).
```

LE and EQ are also preserved and reflected. The concrete target coordinates
remain semantic minima; only comparisons on this selected family have been
reduced to finite keys.

The baseline numerical pair witness was newly published in A-R1032 at
`46926501b0f3bb0ab4847d4fad5cd0c9be2b6711`. Its
`firstPair_eq_of_presents` identifies the symbolic first target with
epsilon_0*(omega+1). This branch deliberately retains the symbolic baseline
interface and needs no new witness assumption. Numerical calibration of the
higher sibling values remains outside this checkpoint.

## 3. Coordinate growth is stronger than increasing maxima

`minimum_source_strictMono` proves that adding a sibling strictly increases the
unit source coordinate itself. A fixed old pair with newly appended points cannot
realize these minima.

The stronger `value_add_nat_lt_later_source` proves, for every k<l and finite n,

```text
V(k) + n < mu_l(unitSource).
```

If the later source were at or below the earlier least top, the earlier source's
row-one reach would include that later source. Transitivity with the later
source's reach to its own top would violate the earlier coordinate's intrinsic
reflection cap. The later source is a limit ordinal, so the strict inequality
absorbs every finite free tail.

The special case `firstTarget_add_nat_lt_source` records this separation from
all ordinary first-unit free tails whenever k>0.

## 4. Exact E compatibility requirements

The source expansion is proved syntactically:

```lean
U.E m (source (k+1)) =
  .child .nil
    (.child .nil (U.repUnit (2^m) .nil (leaves (k+1))))
```

Its rank is exactly

```text
omega ^ (omega ^ ((J(k+1))^[2^m](0))).
```

The existing UnitForest limit theorem supplies strictness of every E approximant
and cofinality of the sequence with indices m+1.

The first doubling step satisfies the new sharp rank bound

```text
rank(source k)
  < rank(E 1 (source (k+1)))
  < rank(source (k+1)).
```

Since the family ranks are strictly increasing in the natural-number key,
`source_E_rank_not_in_family` rules out equality with the rank of any source l.
The separate unit-count proof confirms the literal syntax: source l has one unit,
whereas this first doubling expansion has two.

A full E-compatible constructor must therefore handle repeated units whose
initial forest contains the preceding unit. The current family has neither that
source domain nor a proved target operation for those iterations. Replacing the
expansion by an equal-rank member of this family is formally impossible.

## 5. Concrete cross-family incompatibility

Let X be `RnCrossBlockSource.rootedSource [0,0] 0` and Y be `source 1`.
The previously proved rooted-source valuation gives

```text
rank(X) = epsilon_0 ^ 2.
```

The new source bound uses only the existing J recursion:

```text
epsilon_0 ^ 2
  <= (J 0)^[2](epsilon_0)
  < J 1(epsilon_0)
  = (J 1)^[2](0)
  < J 2(0)
  <= rank(Y).
```

For the targets, numerical inclusion of Fin 4 into Fin 6 pulls every cover of
`chainCode 2 0` back to a cover of `siblingCode 1`. The four-point top has
index 3 and the six-point top index 5. Strict increase of a cover makes the
target inequality strict:

```text
canonicalValue 2 (siblingCode 1)
  < canonicalValue 2 (chainCode 2 0).
```

The proof uses actual canonical values and original code covers. It uses no
numerical description of the first pair, epsilon_omega, target-pair tables, or
literature suppliers.

`no_monotone_joint_calibration` negates the existence of any monotone H on
ordinals taking rank(X) to the two-unit chain value and rank(Y) to the sibling
value. At least one fixed assignment must change before these two restricted
correspondences can become parts of a common rank calibration.

## 6. Other boundaries

- These are positive-cover minima. No theorem says that every omitted row edge
  is false in the joint minimum.
- A-R1030 / `RnPositiveExactNoGap` refutes the earlier fork-plus-tail separation
  example. That example and its incorrect endpoint arithmetic are unused here.
- Tail nesting with a proper outgoing row-one edge from a tail point violates
  the present CrossingTailTop condition. The generic theorem does not silently
  include such forests.
- No primitive-recursive admission theorem for all codes of this shape, complete
  notation-system range, arbitrary-unit translation, gain-2 law, or L(1)
  conclusion is claimed.
- The old unchanged epsilon_0 extent-cofinality obstruction is not reproved.
  The E rank gap and the concrete two-family order reversal are different,
  new restrictions on these actual constructors.

## 7. Verification

All four Lean modules were freshly rebuilt in the separate boundary overlay with
pinned Lean 4.32.0-rc1. The [persistent receipt](../../../lean/verification/results/rn-limit-row-placement-20261214.json)
records source hashes, compiler output, source-unchanged checks, and reproduction commands. The audit imports the compatibility module and checks every
definition and theorem in all three implementation namespaces transitively, including generated declarations and normalized private names. It rejects
new axioms and any dependency outside propext, Classical.choice, and Quot.sound.

Final audit result:

```text
150 declarations
119 theorem declarations
71 explicitly required public theorem interfaces
29 typed acceptance examples
allowed axioms: propext, Classical.choice, Quot.sound
```

The examples independently retain the generic coverability and anchor premises,
use unconditional concrete original-code minima under a pure-R2 presentation,
check LT/LE/EQ calibration, verify the literal E/rank obstruction, and verify the
cross-family reversal and no-monotone-calibration theorem.

The complete public interface list is enforced by `RnLimitRowAudit.lean`.
No sorry, admit, native_decide, new axiom, upstream edit, or original-repository
write is used.

### Frozen implementation SHA-256

| File | SHA-256 |
|---|---|
| RnLimitRowMinima.lean | `3bd36de7a85609d6c2687390b0ad1592f6b26eac931a6bf88633fd91e440a57e` |
| RnLimitRowCode.lean | `df574818464fc667978256795e7f12644a3702f3f1550fd2aaa73212326ff29b` |
| RnLimitRowCompatibility.lean | `35648c0dc854d14622d9fdfd75c0160e085e76a4a2c5362f5dfdf06f9747c3cf` |
| RnLimitRowAudit.lean | `eb60c5d3fff42b17076b0f7493aab7f528f8cfed2d1fe4990f9643c6af10c138` |
