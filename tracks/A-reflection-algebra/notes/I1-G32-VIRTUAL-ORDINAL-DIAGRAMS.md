# G32 / I-1: virtual ordinal-diagram models descend to the ground

**Set-theoretic deductions on paper.** The Lean orbit theorem in
ReflectionDiagramOrbit applies in the extension. The present
argument descends its finite certificate to a ground system. No
existence of a finite orbit on an uncountable carrier is asserted.
In particular this is not a new proof of general I-1.

## 1. The canonical construction on a countable ordinal is absolute

Let the carrier δ be countable in the ground. The low and high
views inside the ordinal diagram recursion are countable
structures in a countable language. Once the interpretations of
their row predicates are fixed, the existence of an elementary
map with the designated pins is an analytic assertion relative
to their complete satisfaction tables: a proposed graph is a
real; totality, pins, the fixed initial cut, and agreement on
every formula with finite assignments are an arithmetic test
using the tables as real parameters. The satisfaction tables
themselves are ground objects by ordinary recursion on formula
syntax. We do not assume uniformly arithmetic truth without
those tables.

Analytic existence with ground real parameters cannot first
become true in a set-forcing extension: represent it by the
ill-foundedness of a tree on natural numbers. A rank on a
well-founded ground tree survives forcing. Thus the same
embedding-existence tests have the same truth whenever the
views have the same interpretations. Transfinite induction
on the top, with the low phase before the high phase there,
now proves agreement of the entire canonical Fact relation
on δ between the ground and every set-forcing extension.
In particular, forcing over a countable carrier does not evade
the missing ordinary ordinal-diagram orbit or create new
full-row facts.

## 2. Uncountable carriers have a canonical virtual version

Fix an arbitrary infinite ordinal δ in V, and use a weakly
homogeneous collapse to make δ countable. In the collapse
extension build the ordinary canonical full diagram of §1's
recursion on δ. Each individual fact has finite ordinal
parameters from V (the row, its step and δ). Homogeneity
therefore decides its truth. Let D in V be the resulting set
of facts, defined from the forcing relation by Separation.
In the chosen collapse extension D is precisely the ordinary
canonical Fact. This construction need not give the *ordinary
ground* canonical facts if δ was uncountable there.

The result is independent of the collapsing forcing. If another
set forcing makes δ countable, compare its extension with the
homogeneous collapse in a common product-forcing extension.
Both already have countable δ; §1 implies that their ordinary
canonical diagrams agree in the product. Homogeneity identifies
their common facts with D. Equivalently, one can build D by
the same two-stage well-founded recursion in V with virtual
elementary existence (existence of the pinned map after a
collapse of the views) in place of ordinary existence. At each
recursive step the chosen collapse makes both views countable,
so analytic absoluteness identifies the virtual test with the
ordinary one there. This is why the test can be reused at later
steps without a fresh choice of incompatible fact data.

## 3. The full interface and the finite chart descend

D is a full ImageSys in V. Pointer is a statement about its
ground finite facts. Reflection of any ground finite input
test has a witness in the collapse extension. Keep only its
values on the finite test. This finite tuple of ordinals belongs
to V and has exactly the required preservation and pins, which
are verified against the same ground D. Extend the assignment
arbitrarily off the finite domain. Singleton interpolation
likewise adds one ordinal and verifies ground rows; its witness
is already in V. Its iteration supplies the full image axiom.
The carrier is the same well-order in V.

Consequently it suffices that for each input length B there is
some ordinal carrier whose collapse extension has the finite
**ordinal-diagram** elementary orbit from
ReflectionDiagramOrbit.general_i1_of_diagram_orbits. The
extension certifies each row. For each input keep the finite
tuple of chart ordinals in V and fill unused names arbitrarily;
the facts and strict comparisons are ground data. The standard
rank proof then runs in V, including all later calls of
unbounded finite width. This criterion uses only virtual maps
of the canonical first-order relational diagrams, not membership
embeddings, but its orbit-existence assumption is still open
as a pure-ZFC construction. No strict consistency comparison
is claimed.

## 4. Recovering this criterion from the finite virtual-height bound

This explains the relation to G31; it does not prove a strict
separation. First, the virtual diagrams are coherent on initial
cuts. After a single collapse of a larger carrier, both cuts
are countable and the ordinary recursion defining facts at a
given top does not depend on points beyond that top. The
absoluteness argument above gives the same coherence in V.
Write D on larger carriers and use its restrictions.

There is a bounded ground code for each set-sized initial
virtual diagram, with an overhead of finitely many ranks.
For a cutoff δ encode its diagram by a set of triples
(top, finite row, step) with top below δ. Code finite tuples
as functions on finite ordinals, not nested pairs of depth
depending on their length. At every recursive stage interpret
the two views on their ordinal carriers using the earlier
entries in this table. Complete satisfaction tables of these
set structures have uniform finite rank overhead: their
entries are natural-number syntax and assignments in finite
powers of ordinal carriers. In the virtual test use a common
collapse of δ, its regular-open algebra, and a Boolean matrix
for a total elementary map between the two views (as in the
bounded Boolean coding in the G31 proof). Every matrix cell is
an element of that one algebra; the pins and truth agreement
are checks on fixed finite products, finite assignments,
Boolean operations, and the satisfaction tables. Any necessary
power sets and witness tables have rank below δ+N for some
fixed finite N; recursing over fewer than δ many tops adds
only a finite overhead when the tables are stored as sets
of rows. The same applies to one satisfaction assertion in
a clipped diagram. In a transitive rank segment containing
these full bounding sets the codes have their ground truth,
by their defining tests and uniqueness of the two-phase table.
This is a bounded coding assertion about the ground objects,
not a truth predicate for the segment.

Now suppose the virtual membership map j of G31 has critical
sequence κ₀,…,κ_(B+2) below its source height, with the G31
spacing. Set e=κ_(B+1)+1 and c=j(e). The bounded codes on
[0,e] are safely below κ_(B+2), and their target analogues
are below j(κ_(B+2)); both fit in the respective ground rank
segments. For any first-order formula of the ordinal diagram
language and finite parameters in [0,e], express its
satisfaction in the *high view* by the indicated bounded
ground code. Applying membership elementarity of j and then
its ground correctness on the target shows that j restricted
to [0,e] is elementary between the high views of D on
[0,e] and [0,c]. Do not claim that it acts on graphs of
other virtual maps. It fixes everything below κ₀ and carries
κᵢ to κ_(i+1) for i≤B. In a further collapse making the
common carrier [0,c] countable, this is exactly a finite
orbit for the canonical ordinal diagram, by the independence
argument above.

Thus the previous finite virtual-height hypothesis supplies
the new diagram-orbit hypothesis. The latter asks for an
elementary map of a fixed ordinal relation language alone.
Finding it without the membership witness is the outstanding
step.
