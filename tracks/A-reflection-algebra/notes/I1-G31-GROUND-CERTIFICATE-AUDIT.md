# G31 audit: ground ranks, countable carriers, and the critical sequence

This is a set-theoretic audit on paper. It separates the existence of a
ground certificate from the existence of a ground virtual embedding.
The bounded-height result and its large-cardinal hypotheses are otherwise
unchanged. It is not a new proof in ZFC alone.

## 1. No assumption that an extension's whole orbit lies in the ground

The notation θ(i)=κ_i in the suffix-transport note describes the
indices needed by an individual seed. The extension's infinite sequence
of critical points need not belong to V. Every **finite** tuple used in
one seed belongs to V, because its entries are ordinals of V. Define
the total Lean-style chart in V by using the specified finite tuple
through the last name and a constant value outside that tuple.
The certificate only constrains names through the last name. All
transfers refer to finite ground tuples and the ground Fact predicate.
No coherent family of forcing extensions is needed.

There is also a separate way to obtain an infinite ground chart when
virtually I3 is given. In V form the set tree of strictly increasing
finite lists of carrier points on which every strictly increasing
sublist of length at least two is a fact for every admissible step
(positive and smaller than the length). This uses a finite check per
node; it is a tree under initial segment. The extension's orbit is
an infinite branch by suffix transport. If the tree were well-founded
in V it would have an ordinal rank function there, which would
preclude that branch in the extension. By dependent choice a branch
therefore already exists in V. This branch, not necessarily the actual
critical sequence, supplies a single ground chart for all seeds.
Arbitrarily long finite charts alone do **not** imply this branch:
the tree need not be finitely branching. The varying finite-height
proof uses its individual finite charts and does not assert a common
infinite branch.

## 2. A countable ground reflector suffices, even for all seeds together

Assume an ambient well-ordered full system in V, with strictly
increasing fact lists and steps positive and less than the list
length. Use the singleton interpolation interface. Start from a
nonempty countable subset X of its carrier. At each stage add the
following witnesses for requests with all input points in the
current subset.

* For each fact and finite set of points below its top, pick one
  reflector and add its values on those finitely many points, not the
  whole range of the reflector.
* For each odd suitable fact and permitted source point, pick and
  add one singleton interpolant.

There are countably many requests and finitely many new points per
request. Pointer does not need a new point. Take the union of the
ω-stage sequence. A request on the union uses finitely many inputs,
so they already belong to one stage. The restricted system satisfies
reflection by restricting the chosen witness on the finite set and
using arbitrary values elsewhere. It satisfies interpolation by the
chosen point, and pointer by restriction. Bounded facts on the
original points are unchanged. The collapse is a countable ordinal
with the transported full system and the selected seed certificates.

For finite virtual height with different witnesses per input length,
choose one finite ground chart for each valid code. There are
countably many codes. The two-pad Fact test is the same predicate on
tuples regardless of the chosen ordinal carrier ceiling; the carriers
can all be enlarged to one ordinal cap above their countable set of
ceilings. Reflection and interpolation use images below the incoming
top, so this enlargement does not change the proof of either axiom.
Now start the hull from the union of the selected finite charts.
Thus a single countable ground system certifying every seed exists
under the finite-height hypothesis too, without assuming any one
orbit for all seeds.

## 3. Descriptive-set-theoretic interface

Existence of such a countable system with a certificate for every
valid code is expressible by a Σ¹₂ sentence of second-order
arithmetic. The real code gives a linear order on a subset of ℕ and
its fact relation. Its only universal real quantifier need assert
that the order has no infinite descending sequence. Reflection is
arithmetic because the data and candidate images are finite:
strictly increasing facts supported on a finite test set have
bounded length and bounded step, giving only finitely many facts
to preserve. Interpolation is arithmetic via the singleton form;
pointer and the existence of a finite chart for each natural pattern
code are arithmetic as well. This is a coding upper bound, not an
equivalence to general_i1, a ZFC existence proof, or a proof of
totality of Laver F. It gives an exact finite-data target for the
pure-ZFC construction instead of requiring one transfinite virtual
embedding or an external sequence.

By [Shoenfield absoluteness](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/25-descriptive_set_theory.pdf#page=12)
this assertion has the same truth in V, its set-forcing extensions,
and L. The same argument works for just one specified finite pattern.
In particular, a ZFC set-forcing construction of such a witness
would already suffice in ZFC. Forcing cannot add a solution to a
ground with no solution. This does not supply the construction.
Finite consistency by itself need not give a well-founded code.

## 4. Independent systems combine without new mixed facts

There is no need even to arrange the certificates in a common Fact
predicate beforehand. Given independently certified inputs, take
their well-ordered ordinal sum and declare a list a fact only when
it lies in a single summand and is a fact there. A pointer premise
shares its first point with the other premise, so the two facts
are from the same summand. Reflect a finite test by applying the
local reflector in the marked top's summand, and leave every point
outside that summand fixed. The map is increasing across summand
boundaries, meets all pins, and preserves facts in each summand.
For singleton interpolation the point to insert is between points
of the given fact, so it already lies in the same summand. Use the
local interpolant. No mixed facts or cross-summand interpolation
are needed. Then take the countable hull and restrict to ordered,
bounded-step facts.

Consequently a well-ordered certificate for each seed in its own full
system is equivalent to one countable shaped full system certifying
every seed. Here the comparison is between two formulations of the
**certificate problem**, not with bare I-1. For genuinely different
ordinal carriers, the preceding proof works directly on the
dependent ordinal sum. Alternatively, pad each ordinal carrier to
a common cap by adding only fact-free points above it: the marked
top and all points of a reflecting finite test remain in its original
carrier; singleton interpolation likewise stays inside it.

Lean checks the finite-witness hull and restriction
(`ReflectionCountableHull`), the ordered bounded-step restriction
(`ReflectionShapedFacts`), and the lexicographic gluing for systems
on a shared carrier (`ReflectionBlockSum`). The real coding and
absoluteness conclusions are mathematical deductions on paper.
