# Canonical boundary marks: an unconditional ZFC chart, not a clique

The Lean development constructs arbitrarily high initial cuts below any
uncountable regular initial ordinal. The finite sampler remembers signed
ternary facts, positive *global* pairs, and an extra unary predicate.
Sampling global pairs instead of just ternary atoms is essential here.

* At a stable cut b, any true T(x,y,b) with x<y<b is a global pair.
  This allows the sampler below a to transport facts whose roof is b
  even when the reflector sends b to a. It gives T(a,b,b+1).
* If b already samples the enlarged language, the mark T(x,b,b+1)
  implies a target-independent property of x, called MarkProfile.
  It says that every finite pinned diagram can be sampled below x
  while turning its global pairs into facts at the roof x. At a stable
  x this is equivalent to the positive global-pair sampler at x.
* For T(a,b,b+2), the F-point b+1 moves to a+1. A triple with
  middle b and roof b+1 is now visible. Its first point satisfies
  MarkProfile, so preserving that unary predicate in the sampler
  establishes the required new triple with middle a and roof a+1.

The resulting canonical chart X has edges T(X_i,X_j,X_j+2) for
**every** i<j, not just one pair. All X_i can be countable. The
points can be separated enough to keep each successor available.
This does not give T(X_i,X_j,X_k) for i<j<k: all chart points past
X_j may be strictly above X_j+2.

One application is an unconditional canonical certificate for Clean
tapes whose demands are all ternary and whose active roofs are never
used as a head or middle. The heads and middles themselves may
overlap arbitrarily, in particular the active hulls need not be
disjoint. Send a roof name i+1 to the successor of the chart point at
i, and keep all other names at their chart points. This is a theorem
about the literal raw rank via the existing canonical certificate
transfer, not a modified tape or a Python simulation. In twoLeaf,
one active roof is used as the next middle, so this construction does
not replace the separate noncanonical twoLeaf theorem.

## Arbitrary prescribed bounded tails (paper proof)

Here is a uniform ZFC extension of the two-successor argument; the
general infinitary interpretation below is not yet formalized in Lean.

Fix an uncountable regular initial ordinal k and a nonzero ordinal
delta < k. Use the canonical T structure on [0,k), expanded by
L(x,y) meaning a global pair in this carrier. The actual T values on
smaller initial segments agree by uniqueness of the earlier-top
recursion. A cut b is stable if any pair x<y<b surviving to b has
L(x,y). Initial cuts elementary for the formula

    exists z (y<z and not T(x,y,z))

are stable: if a surviving pair fails at a later roof, such a cut
would already contain a smaller failure, contrary to top-down closure.

### Interpret the tail in the initial-segment language

In a stable initial segment [0,b), add formal tail labels s<delta;
s stands for b+s, distinct from every element below b. For each roof
label r<delta, construct a formula for T(x,y,b+r) with any permitted
arrangement of main-segment variables and earlier labels as x,y.
Use the existing T on triples all below b. For two main-segment
points x,y and roof label r, the formula is L(x,y): any true triple
at b+r clips to a triple at b (or already has that roof), and stability
is exactly what upgrades this to L. The reverse is immediate.
Unordered triples always have the constant false formula.

For a middle label s<r, apply the defining earlier-top test. Each
finite F below b+r is specified by a finite increasing tuple below
b and a finite set of labels less than r. It suffices to test F
containing the first and middle pins; enlarge any other F and restrict
its response. Encode a response by assigning to each F-position a
main-segment variable or a label less than s. This gives exactly the
bound that every image lies below b+s. Require strict order, the
fixed points below the first pin, the pinned image of the middle,
and preservation of every true T triple from F. In this last clause,
each input triple with a tail roof has an earlier roof label than r;
each image triple with a tail roof has an earlier roof label than s.
So every occurrence on both sides has already been interpreted.
Sorts determine order and equality involving labels. The only
remaining choices are the finitely many main-segment image values.
Thus the statement is a conjunction over the length of the low
tuple and the finite tail tests, followed by the universal low tuple,
a disjunction over image-label assignments, and existential
quantification of finitely many main-segment values. This is an
infinitary formula with finitely many free variables. Recursion on r
and the actual earlier-top equation prove it equivalent to the
literal canonical T on [0,b+delta). The translation is independent
of b, provided b is stable. No first-order definability of the
entire diagram or own-cap predicate is asserted.

### Obtain many cuts that support the interpretation

There are at most lambda=max(aleph0, |delta|) defining formulas and
subformulas: a finite test and image assignment has at most lambda
choices, and the only recursive references are to earlier roof labels.
Include their negations, the displayed stability test, and the finite
Boolean combinations, substitutions and existential closures needed
to sample tuples. The closure still has size at most lambda, which
is strictly less than k. Every formula has only finitely many free
variables. In the expanded structure on [0,k), choose one witness
function for each existential formula in that fragment. Starting
from any bounded initial segment, repeatedly close under the
functions on finite tuples and pass to an initial segment containing
the result. Each intermediate stage stays bounded by regularity,
and the union of the omega sequence does too. Each finite tuple
appears at one stage. This produces cofinally many proper initial
cuts elementary for the fragment, by induction on formulas, including
their infinitary conjunctions and disjunctions. Increasing unions
remain closed for the same finite-tuple reason.

Take two such cuts a<b with a+delta<=b. For a test F below b+delta,
sample its main-segment portion into [0,a), fixing all entries below
a and preserving its order and every relevant instance of the
previous formulas, along with T and L. This uses one finite
existential diagram in the fragment, true in [0,b) and therefore
in [0,a) over the protected parameters. Send each tail point b+s
to a+s without changing the offset. The entire response is below b,
and sends b to a if b is in the test. All triples across the two
parts and inside the tail are preserved by their translations.
This is the defining test for T(a,b,b+delta).

### What this does not buy

The conclusion supplies genuinely canonical pairs with an arbitrarily
prescribed bounded roof interval. It does not say that one pair
works for every delta; the elementary fragment and the two cuts can
change with delta. The separation a+delta<=b is used to bound the
images of the translated tail. Consequently taking delta to be the
successor-cardinal cutoff for this very b is not allowed. Likewise
the construction does not put an omega-chain into one fixed roof:
our cuts may be farther apart than the supplied tail interval.
The remaining problem is the common-roof coherence, not another
finite successor rung.
