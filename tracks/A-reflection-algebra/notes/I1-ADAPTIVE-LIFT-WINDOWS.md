# Adaptive pointer lifts: exact finite windows and a length barrier

The fixed shadow keeps one selected cutting address. In the adaptive
test, a noncanonical row may choose any of its literal earlier
addresses at least 3, or choose a root if it has a literal address
below 3. Each native E row retains its pointer. Choices can change
from tape to tape; the same choice must serve both edges at a middle
tape. The edge test permits **any finite nonempty pure run**, not
just a pure call with the raw move's index.

Lean proves the finite layers contain exactly the enumerated choices.
It proves exact window feasibility by a layer-by-layer dynamic
program. The program uses a verified memoized cap closure per source,
shared by all next-layer candidates. A König argument shows that
from every position of an infinite proposed obstruction some finite
window must fail: otherwise compatible finite lifts would give an
infinite pure descending path. Finite layer size is enough; there is
no assumption of a uniform bound on the size of layers.

## Two real materializations, incompatible shared choice

The raw controls check an actual M followed by a cut to its first
eight rows, then a second actual M. All three tapes are valid and
complete. Every single edge has an adaptive lift, but there is
**no simultaneous lift across both edges**. The compiled query
returns (true, true, false) for the two one-edge windows and their
two-edge concatenation.

The left edge allows exactly these middle words:
- [0,3,4,0,6,6], [0,3,4,0,6,7].

The right edge requires one of:
- [0,3,4,4,6,6], [0,3,4,4,6,7],
  [0,3,4,5,6,6], [0,3,4,5,6,7].

Thus the conflict is in the fourth pointer slot of the same real
middle tape, not a failure of either isolated test. In addition,
one genuinely moving M fails the fixed test but passes the adaptive
test by keeping a literal 0, while a paired moving M fails even the
adaptive test. These are verified controls for the modeling
distinction, not counterexamples to I-1.

## Arbitrary contextual choices and stutters are not enough at equal size

There is a stronger barrier than choosing literal addresses. Two
consecutive genuine M's on valid complete tapes take lengths
**4 → 5 → 7**. There are only two pure tapes of length four, the
words [0,0] and [0,3]. From the first there is no growth; from the
second the first growth leaves an all-root word. An all-root word
can never grow again. Thus no length-preserving simulation of
these two M's in pure words exists, even with arbitrary contextual
choices, arbitrary finite pure paths, and permission to stutter.
Lean checks the raw moves and the impossibility, not just an
enumeration bound at the target lengths. A separate same-length
example rules out strict simulation at each single move by a
three-state raw chain and only two pure states.

The obstruction is to a representation, not to rank existence.
Any globally valid pure-shadow proof now needs a size-changing
representation, a richer target rewrite system, or a different
argument that does not simulate each raw materialization in a
pure path.
