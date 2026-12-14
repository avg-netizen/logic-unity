# G32: the full base needs a jointly sampled ladder

This note separates the two low rows from the further high rows
needed by the full two-leaf certificate. The actual low pattern is
the fixed base, with rows [0,1,2]/1 and [0,1,2,3]/1.

## 1. Necessity: one full base produces every Clean forest

Let S be any full reflection system on a linear order, and suppose
$a<b<c<d$ carry both base facts $[a,b,c]/1$ and $[a,b,c,d]/1$.
Call $x<a$ marked if $[x,a,b]/1$ is a fact. Given a finite
set of marked points, reflect the four-entry fact on the test
consisting of those points, $a,b,c$, and any extra cut $q<a$.
The reflector fixes everything from the old test below $a$,
pins $b$ to $a$ and $c$ to $b$, and sends $a$ to a new point
$u$ above that finite lower test but below $a$. The following
facts arrive **in the same finite reflection**:

* The first base triple becomes $[u,a,b]$, marking $u$.
* Each old marked triple $[x,a,b]$ becomes $[x,u,a]$.
* Each old boundary fact $[x,y,a]$ becomes $[x,y,u]$.

It follows by countable iteration that there is a strictly
increasing chart below $a$ carrying every ordered triple and
every boundary pair, with every chart point marked. The
construction can run above any prescribed sequence of cutoffs
below $a$. In a countable carrier this can make the chart
cofinal below $a$; no assertion of countable cofinality is
made for arbitrary carriers. Separately, reflecting the first
base triple can clone the top $a$ of finitely many boundary
facts to a single point arbitrarily high below $a$.

Lean checks this as ReflectionBaseLadder. Applying the existing
finite chart lemma gives CleanRows certificates for **every
finite forest** in the same carrier, using the underlying
reflection system. In particular a full certificate of *any
valid tape* has this consequence, since the two base rows
are part of validity. The argument uses neither pointer
nor interpolation, so that consequence cannot be obtained
merely by finding another interpolation formula. The
already-constructed single Clean two-leaf system does not
supply this jointly sampled ladder merely from its proof.

## 2. A sufficient lower-world interface

Start with the one-port lower-world reservoir from the ZFC
Clean two-leaf proof: the old triples reflect, and designated
lower pairs $P(x,y)$ give boundary facts at a new point $A$.
A marked lower cut $u$ must absorb a finite test below the
boundary into the region below $u$, fixing points below $u$
and preserving the old triples. For every tested port pair
it must produce the ordinary image triple $[h(x),h(y),u]$.
In addition, for any finite test we must choose a marked $u$
above all tested lower points, such that

* tested port pairs already have ordinary top $u$, and
* each tested marked point $x$ has port pair $P(x,u)$.

Then append $A<B<C<D$. Keep the old triples, declare the
designated port facts at $A$, and declare $[u,A,B]$ for marked
$u$. Add the two base rows at $A,B,C,D$. The lower and port
facts reflect as before. A marked fact $[u,A,B]$ uses the
cut at $u$ and maps $A$ to $u$. The upper two facts use the
joint sample: fix the tested lower points and send $A$ to $u$,
$B$ to $A$ and, when present, $C$ to $B$. These are exactly the
three cases in the extension step of §1. The resulting full
Sys has just step-one facts, so pointer and singleton
interpolation are vacuous in this particular model. It gives
the two base rows, not the remaining three facts of the
two-edge seed. Lean checks this construction in
ReflectionBaseConstruction.

## 3. A stationary sufficient hypothesis, not a ZFC witness

The profile in §2 can be realized from an ineffable cardinal
λ. We use only the [coherent-list formulation of ineffability](https://www.dmg.tuwien.ac.at/holy/smallembeddings_web.pdf#page=9).
Let T be the canonical ternary relation and let P(x,y) now say
that T(x,y,t) holds for every t>y. As in the global-port note,
for every regular uncountable y the P-predecessors of y
contain a club C_y in y.

Choose the club E of cuts u<λ such that
$[0,u)\cup\{\lambda\}$ is elementary in $([0,\lambda],<,T)$,
by closing under Skolem functions. At each regular uncountable
y<λ put $L_y=C_y$. At each singular limit ordinal y choose
$L_y$ cofinal in y of order type $\operatorname{cf}(y)<y$;
other entries can be arbitrary. Ineffability gives a
stationary set H of y where $L_y=L\cap y$ for a fixed L.
H has no stationary subset of singular limits: pressing
down the order types would give a stationary subset with
constant order type, whereas two such coherent cofinal
initial segments have strictly increasing order types.
The nonlimit ordinals are nonstationary. Consequently
H restricted to regular uncountable cuts is stationary.
On those cuts $L\cap y$ is club in y, hence L is club in λ.
The set $U=H\cap E\cap L$ restricted to regular uncountable
cuts is stationary, and $x<y$ in U implies $P(x,y)$.

Choose a limit point α<λ of U. Since E is closed, α belongs
to E. Take the lower world to be the canonical T on [0,α),
and the ports to be its unbounded-top pairs at α. Every
two points of $U\cap\alpha$ form a port; those points are
cofinal in α. Downward closure of each top interval makes
every port pair in a finite test already have top $u$ when
$u$ is above the test. This supplies the joint sampling in
§2.

For $u\in U\cap\alpha$, the two elementary substructures
$[0,u)\cup\{\lambda\}$ and $[0,\alpha)\cup\{\lambda\}$
are nested and elementary. Their ordinal collapses are
the canonical structures on $[0,u]$ and $[0,\alpha]$;
condensation uses the finite defining clauses for T.
The resulting elementary map fixes everything below u
and sends u to α. Pulling back a finite positive diagram
that includes α as a pinned point gives $T(u,\alpha,\alpha+1)$.
Any finite lower test can now be reflected together with α;
the pin $\alpha\mapsto u$ forces all lower test images
strictly below u, and every tested port stays a true triple
with top u. This supplies exactly the marked-cut clause.

Thus the two-row full base has a well-ordered certificate
under this explicit stationary hypothesis, hence so do all
Clean forests by §1. A countable elementary submodel
containing the base points preserves the finite reflector
scheme and makes the carrier countable. This argument does
not claim the stationary step in ZFC, a full twoLeaf
certificate, or general I-1. Its ZFC construction problem
is now concrete: produce jointly sampling marked cuts,
rather than merely many unrelated cofinal ports.
