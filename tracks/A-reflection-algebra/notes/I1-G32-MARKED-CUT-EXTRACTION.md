# G32: exact extraction and a stationary-reflection construction

This follows the [marked ladder construction](I1-G32-FULL-BASE-LADDER.md).
It neither assumes a global thread through the port clubs nor infers
unconditional I-1.

## 1. Necessity of the sampled lower world

The implication from a marked reservoir to the full two-row base
has a converse for ordered, bounded triple reflectors. Boundedness
means that a reflector for a triple with top z sends tested points
strictly below z. It does not mean a bound on the size of any test.
The four-entry reflector requires no image bound.

Suppose the two base facts are at A<B<C<D. Restrict the triple
relation to points below A, and take the **actual** boundary facts:
P(x,y) means [x,y,A]/1, and Mid(u) means [u,A,B]/1.

* Ordinary triples and port triples reflect into the lower world by
  the image bound at their top. This is where boundedness is used.
* Reflect [A,B,C,D]/1 on the entire finite lower context together
  with A,B,C. This preserves all old tested points, moves A to a
  new mark u above the context and below A, and jointly gives
  [x,y,u]/1 for each tested port and [x,u,A]/1 for each tested mark.
  A second sample supplies a larger marked partner for u.
* Reflect [u,A,B]/1 on the finite context together with A. The pin
  A → u and strict order preservation force every lower image
  below u, and the old port images land at u.

Lean checks the extraction in ReflectionBaseExtraction. The
diagram-recursive full system meets the ordered and bounded
requirements: the finite images are at most the strictly earlier
source cap. ReflectionBaseDiagramExtraction checks this connection.
Thus a base witness in that system yields an actual joint sampler,
not just a sequence of successful individual port tests. The
construction in the previous note goes back from a jointly sampled
reservoir to a base witness in a (possibly different) full system.
Nothing here asserts that the newly constructed facts are already
facts of the recursive diagram model.

## 2. Stationary reflection is enough; no coherent club list needed

Let λ be regular uncountable. Write R for the regular uncountable
cardinals below λ. Assume R is stationary and that any stationary
S ⊆ R reflects at some regular uncountable y<λ, i.e. S∩y is
stationary in y. In fact the proof uses this reflection only for
the finitely defined current sets S below. A weakly compact λ
satisfies this assumption by Π¹₁ indescribability: stationarity
of a predicate on the ordinals of V_λ is a Π¹₁ assertion and
can be reflected to an inaccessible initial segment. See the
stationary trace at inaccessibles in
[Cody, Adding a Non-Reflecting Weakly Compact Set](https://projecteuclid.org/journals/notre-dame-journal-of-formal-logic/volume-60/issue-3/Adding-a-Nonreflecting-Weakly-Compact-Set/10.1215/00294527-2019-0014.pdf#page=4).

Use the same canonical T, global predecessor relation P, clubs
C_y ⊆ {x : P(x,y)}, and club E of elementary cuts as in the prior
notes. We use **fusion**: P(x,z) and P(z,y) imply P(x,y).

Maintain a finite increasing P-clique x₀,…,x_{i−1} inside E,
with the following stationary set of candidates:
\[
 S_i = R\cap E\cap\{z: \forall j<i\; P(x_j,z)\}.
\]
Start at S₀ = R∩E. Given S_i, the set of regular uncountable
y at which S_i reflects is stationary in λ. Indeed, for any
club D apply the hypothesis to S_i ∩ lim(D); a reflection
point of that set lies in D and reflects S_i. Intersect this
trace with E. For each y in the result choose an x(y) in
S_i ∩ y ∩ C_y, using stationarity in y and the club C_y.
Then x(y)<y, and all previous x_j are predecessors of x(y).
The function y → x(y) is regressive, so pressing down gives a
stationary fiber with common value x. Set x_i=x. It is larger
than the earlier points and is in E. Every y in the fiber has
P(x,y); fusion with P(x_j,x) also places y in S_i. Thus the
entire fiber belongs to S_{i+1}. This last step is essential:
a stationary set need not reflect **in itself** merely by the
stationary reflection principle.

Take a = sup_i x_i < λ, so a ∈ E. The x_i are cofinal in
a and every ascending pair is global P. Every x_i is marked
relative to a: the nested elementary cuts in ([0,λ],<,T)
at x_i and a induce the capped elementary embedding fixing
everything below x_i and mapping x_i to a. Diagram pullback
then gives T(x_i,a,a+1) by condensation. The canonical
adapter from the previous note now supplies a well-ordered
full base and hence all Clean forest certificates, conditionally
on the stationary reflection hypothesis. A countable collapse
is available by the same elementary-submodel argument.

The new argument does not require an ineffability thread, or
a stationary clique. It uses stationary reflection, pressing
down, and the specifically transitive global port relation to
get a countable cofinal clique. The stationary argument is on
paper; Lean checks its interface and extraction, not the
existence of the stationary trace. The resulting full base
model has only step-one facts: the extra rows of full twoLeaf
and general I-1 are still open.
