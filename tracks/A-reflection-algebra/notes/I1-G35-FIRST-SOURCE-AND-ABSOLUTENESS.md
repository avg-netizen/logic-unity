# G35: exact first-source test and absolute least witness bounds

This gives a finite simultaneous test for the first possible source
row at an initial ordinal, and rules out deciding either G35 outcome
by a set-forcing separation. It does not assert independence or
existence of either witness.

## When can a known port middle itself be a source?

Fix an uncountable initial ordinal a and put b=a+1, c=a+2.
Let P(x,y) denote the global pair, meaning T(x,y,t) for every t>y.
Then **T(a,b,c) is equivalent to the following simultaneous test**:

> Given a finite set F below a, choose w below a and above all of F,
> such that P(x,w) for each x in F with T(x,a,b).

For necessity, reflect the finite test F together with {a,b}, then
write w for the image of a. The response fixes F, pins b to a,
and puts w below a and above F. Each tested T(x,a,b) becomes
T(x,w,a). The successor-cardinal cutoff lies at or below a for
every w<a, so this is exactly the global pair P(x,w).

For sufficiency, keep a finite lower test fixed, send a to the
chosen w, and send b to a. This preserves every earlier positive:
tops strictly below a are untouched; a top at a has fixed lower
points and hence a global pair, so can be lowered to w; a top
at b with both lower points strictly below a can be lowered to a;
a top at b with middle a is exactly an incoming marked head
and is covered by the test. There are no other points below c.

More generally, if T(a,b,c) at **any** b,c above the uncountable
initial a, then the incoming marks T(x,a,b) have cofinally many
joint global port middles below a, by the same necessary argument.
In particular every finite set of global port predecessors of a
has cofinally many common middles below a. At a=ω₁ this demands
genuine countable global ports, not just arbitrarily tall finite
local tests. The known club of predecessors of a alone does not
supply this downward requirement. Since a regular a already has
global predecessors, finding any later T row headed by such an a
would give the canonical four-clique by the local-roof lemma.

Lean checks the exact finite test with an abstract stable roof
(`first_source_iff_joint`), that each uncountable initial
ordinal satisfies its stable-roof premise
(`stable_of_uncountable_initial`), and the general necessary
condition (`earlier_global_ports_of_initial_source`).

## Countable roofs already decide global ports

An initial cut q can reflect **every finite signed T-profile** from
anywhere in the ambient ordinal diagram, fixing any designated
parameters below q. Such cuts form a club below every uncountable
regular initial ordinal, in particular below the first uncountable.
Use the earlier signed-compression theorem to put every finite
witness with bounded lower parameters below the regular initial
ordinal. The least responses to the countably many profile shapes
are now finitary operations there. Close under them and fill in
the initial segment below retained points. The first omitted point
is a signed cut above the seed. At a limit of cuts only finitely
many pins need to be seated, giving closure at that limit.

At such a cut, an ambient false top for an old pair would reflect a
false top below the cut. Thus q itself decides P(x,y) whenever
x<y<q, even if q is countable and far below the uniform cardinal
cutoff. The first-source characterization above applies also at
these countable stable roofs. The exact test and the cofinal supply
are checked in `ReflectionTernaryStableCuts`. This avoids requiring
that the prospective middle of a four-clique be a regular
cardinal, but still does not arrange a common incoming and
outgoing positive edge.

## Absolute tests, even for least bounds

Let W be a transitive inner model of ZFC with the same ordinals as
V. The identical argument also compares a ground model and its set
forcing extension.

* The virtual full canonical diagram agrees at every ordinal cap.
  Induct on the cap with the low phase before the high one. The
  ordinal points, finite positions and formulas are the same.
  Satisfaction in the indicated set structures is absolute.
  A positive game support computed in W still answers every source
  point in V because those points have not changed. A negative
  ordinal-labelled obstruction still descends through actual
  ordinals; passage to V cannot invalidate it. Thus each row and
  its negation agree in the two recursions. This concerns the
  **virtual** diagram; existence of an actual elementary map on an
  uncountable carrier is not asserted to be absolute.
* The canonical ternary predicate agrees by direct induction:
  tests and responses in its definition only use finite tuples of
  ordinal points. At any fixed ordinal bound, the tree of finite
  increasing T-cliques in W is therefore the very same tree in V.
  An infinite branch from W still works in V; if the tree is
  well-founded in W, its ordinal node ranks stay valid in V and
  exclude an infinite branch. This proves bounded clique
  absoluteness, not merely that each fixed triple agrees.

Consequently both the least roof of a genuine suitable row in the
full canonical virtual diagram and the least ordinal bound with
an infinite canonical ternary clique, **if either exists**, agree
with L and are invariant under set forcing. They are each below
the first uncountable ordinal of L: for the row use the exact
countable full diagram hull in L with its finite chart retained;
for the clique use the countable signed ternary hull in L with
the entire chart retained. Collapse each countable well-order to
its ordinal type. These last deductions about models and forcing
are paper set theory, using the checked condensation kernels.
No forcing extension can give a positive/negative separation for
these specific canonical predicates, and this does not imply that
ZFC decides their common values.
