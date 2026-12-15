# Countable motion must eventually occur in the native diagram

Status: the first existence theorem (a countable two-head roof)
is **Lean checked** as `CountableNativeCuts.first_countable_multiple_heads`,
using standard axioms only. The stronger existence theorem is also **Lean checked** as
`CountableNativeMotion.exists_countable_moving_row` and
`first_countable_moving_roof`. Its Lean proof is shorter: take the
checked two-by-two balanced even hull, renumber its countable
carrier as an ordinal initial section, and prove virtual/native
agreement at all countable caps. The independent collapse proof
below remains a paper proof, not a dependency of the Lean result. The lower cutoff through 3C and the native
terminality obstruction used in the proofs are Lean checked.
This is not a suitable G35 overlap and gives no named value of the
least countable ordinal where motion occurs.

## A countable two-head roof

Assume that each roof below ω₁ has at most one step-two head.
The native unique-earlier-head lemma then makes every row below
ω₁ terminal. Thus there are no step-one rows there.

Work with the set structure on [0,ω₁] in the native signature,
with all rows incident to the top masked. The signature is
countable. At a countable α, include the whole open initial
section [0,α) and the common top ω₁. For every existential formula
with a finite tuple from this countable set, choose a witness
when one exists. Countably many witnesses below ω₁ are bounded
strictly below ω₁, so enlarge the countable open initial
section to include them. Iterate through ω and take the union.
Every finite tuple appears at some finite stage, so the resulting
structure [0,β)∪{ω₁} is elementary by Tarski–Vaught. The same
argument yields arbitrarily large such countable β, and the
chosen β can be a positive limit.

Select three such cuts α<β<γ. Their common-top models are nested
elementary substructures of the same set structure. Since step
one is absent, replacing each common top with its real ordinal
cap yields exactly the native high view. The two inclusions into
the γ model therefore give terminal maps α→γ and β→γ. Any
interior pin strictly between its own source and γ makes the
associated step-two row. This contradicts the hypothesis. At the
least countable two-head roof, all rows are still terminal by
strictly earlier uniqueness.

## There is even a nonterminal row at a countable roof

**Collapse lemma under terminality.** Let λ be an ordinal, with
all roofs strictly below λ terminal. For any set ordinal ambient
structure containing the caps in question, use the full,
unmasked native relation, and take an elementary substructure
M (possibly in an expansion by additional symbols). Let j be
its increasing enumeration and π its inverse on M.

For a<b in M with b<λ, the native terminal row condition of exact
length l+1, l≥2, is equivalent to elementary inclusion of the
two open initial structures below a and b. Indeed the high caps
are clean under terminality, their terminal map is the
inclusion below a and cap to cap, and adding/removing a clean
greatest point preserves/refines the elementary relation:
to add it, split each quantifier into the special top and the
open part and code any row using top as false; to remove it,
relativize to points strictly below the named top.
For each formula, agreement on *all* tuples below a under
relativization to a and b is a first-order assertion with the
parameters a,b. It is preserved and reflected by M. Induct on the
collapsed roof. The old row atoms in each collapsed open
structure already agree with native atoms by induction; all
positive or negative row atoms at the present roof now agree by
the terminal characterization and the preservation of row
shape. Here π(b)≤b, so even the actual collapsed roof belongs
to the terminal-only region. The expanded symbols are not
used in the terminal characterization.

**Existence without a cardinal assumption.** Suppose for
contradiction that all roofs below ω₂ are terminal. Take a
countable elementary substructure M of the full native set
structure on ω₂ containing ω₁. Its increasing enumeration j
cannot be the identity, since its countable domain does not
contain ω₁ while its range does. Let a be its least moved point.
Both a and j(a) are nonzero limits: zero and successors of
earlier fixed points are fixed, and the property of being a
limit is absolute by elementarity of the ordinal order.
Further j(a+1)=j(a)+1 by the definability and existence of a
successor. In particular a+1<j(a).

Relativize to the slice with upper point j(a+1). Its M-part
pulls back, by the collapse lemma, to the actual native view
at a+1. In both views the closed cap is clean, as all rows are
terminal. Thus the restriction of j is a high elementary cap
map with fixed initial part below a, taking the first two pins
a,a+1 to j(a),j(a+1). It realizes
  [a,a+1,j(a),j(a+1)] / 2,
a nonterminal row below ω₂. Contradiction.

**Countable reduction.** Let λ be the first nonterminal roof.
If λ is uncountable, pick a witness to a step-one row at λ if
one exists, in low mode; otherwise choose any nonterminal row
there in high mode. This choice ensures that the witness sees
a clean *target* cap. The source cap is clean by earlier
terminality. In an ordinal set structure containing λ, add
constants for the pins and caps and a total unary function
agreeing with the chosen witness on its initial domain.
A countable elementary substructure M of this expansion
contains the named pins and caps and is closed under the
function. For each formula the relativized elementary-map
scheme, which quantifies over all domain tuples and uses the
function to map them, is first-order. It passes to M. Apply
the collapse lemma strictly below λ. At the collapsed target
π(λ)<ω₁≤λ the high cap is clean by minimality, or the selected
low view masks it anyway. Pins, order, and the fixed region
transfer by elementarity, so the collapsed witness supplies an
actual nonterminal row at π(λ), a contradiction.

Consequently the first nonterminal roof is countable. Its
critical head is already a multi-head roof by the native
nonterminal-head lemma, so the first multi-head roof precedes
the first interior-moving row. Since all roofs through 3C have
unique heads, neither occurs at or below 3C. These statements
only locate the first failure in a countable interval and do
not give a pair of overlapping moves.

## The first conflict is itself fixed

`FirstTwoHeadInteraction` checks the terminal triangle: if a<b are
heads of terminal rows at a common roof c, the factor map a→b is
elementary and yields the literal row [a,a+1,b]/2. Moreover the
lower head a already has cofinally many earlier roofs below b,
obtained by pulling the visible intermediate row back through b→c.

`MultipleHeadLandmark` checks that the least roof γ with two
different heads is definable using one finite first-order formula
once γ is visible. Every elementary map into a cap above γ must
come from above γ and fix it, even in low mode. The critical head
of every nonterminal row is itself a multi-head roof, so it cannot
be below γ; since maps fix γ, it cannot equal γ either. Thus actual
interior motion starts **strictly above** the first countable
two-head conflict. The conclusion does not make that later motion
an overlap.

## A fixed initial segment, and the whole disjoint width range

`CriticalClip.balanced_clip` verifies that any high cap map
moving its first interior point a can be clipped at a+1 to
produce the actual balanced four-pin row [a,a+1,b,b+1]/2, with
b the image of a. Both a and b are limits, so the two blocks are
strictly separated. Consequently **every** high cap map fixes
each interior point at or below the least two-head roof γ,
not merely γ itself: otherwise clip at the least move and
contradict the verified strict critical-head bound.

`OrdinalPartialEven.exists_countable_partial_even` realizes,
for every step l≥2, a single countable native chart of size 2l
with every prefix of length l+m valid at the same step, for
1≤m≤l. The m source positions are followed by l−m spacer
positions and their m image positions; clipping selects the
new cap. This gives the whole disjoint range, including
nonterminal rows, but stops exactly before the overlapping
size 2l+1.

## The first moving roof is fixed; critical heads are unbounded

`FirstMovingShape.first_shape` proves that every nonterminal row
at the first moving roof has exactly two active sources and uses
step at least two. The source cap is a+1, the roof is b+1, and
[a,a+1,b,b+1]/2 is already native there. No step-one row occurs
at or before the first moving roof.

`SuccessorMasks.step_one_limit` proves more generally that step-one
rows cannot end at successors. Thus the high and low views
coincide at the successor caps used when clipping any least
interior move. `FourPinLandmark.first_moving_is_first_four`
defines the least moving roof as the first visible four-pin
step-two roof and proves that any later map starts above it and
fixes the **whole initial segment through it**, in either mask.

`UnboundedNativeMotion.unbounded_critical_heads` anchors the
disjoint even hull above **any prescribed countable cutoff**:
retain the countable initial prefix in the hull seed and in its
ordinal chart. The same four-point step-two construction then
has critical head strictly above that prefix, with countable
roof. So both true critical heads and roofs are unbounded in ω₁,
not just countable in a single example. The hull still produces
disjoint translations; the exact G35 overlap is not supplied.
