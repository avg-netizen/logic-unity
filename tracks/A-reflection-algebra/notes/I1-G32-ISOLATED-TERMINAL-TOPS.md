# G32: any two-leaf model has an isolated terminal pair

Lean: ReflectionForestTerminalTops. This applies to any Clean
reflection system on an ordinal carrier. It does not assume the
recursive definition of the fact predicate.

Suppose the four points $a<b<c<d$ carry facts $[a,b,c]$ and $[a,c,d]$.
The earlier two-leaf bound used the second fact's reflector to create
a smaller triple, not a whole pair of leaves. If there is an extra
terminal top $d'>d$ with fact $[a,c,d']$, reflect the finite set
$\{q,a,b,c,d\}$ below $d'$ for any $q<a$. The reflector fixes $q$,
sends $c$ to $a$, and maps the two earlier facts to
$[x,y,a]$ and $[x,a,z]$ at $q<x<y<a<z$. This is a whole two-leaf
diagram at a smaller head. More generally, if the terminal pair has
$n+2$ ordered tops, reflect the largest and carry the other $n+1$
simultaneously. One terminal top is spent per transfer.

**Consequence for construction.** Choose the least head carrying
any two-leaf diagram. No choice of such a diagram at that head can
allow two terminal tops for its second pair. Thus no scheme that
uniformly prolongs every terminal pair attached to a two-leaf
diagram can produce even one such diagram on a well-order. It is
not enough to build diagrams from uniform open upper intervals of
tops. An isolated terminal fact must be allowed. In the canonical
recursive relation T, the top-down law makes that isolated top
exactly $c+1$ for a terminal pair $[a,c]$. This is a test for the
canonical candidate, not an assertion that the candidate has a
two-leaf diagram.

**Quantitative consequence.** A diagram with $n+1$ distinct tops
of its second pair forces an ordinal gap of
$\omega^{\omega+(n+1)}$ above every point below $a$. The $n=0$ case
is the previous two-leaf bound, which the new module derives
directly for triples. An additional top forces the preceding
diagram cofinally often below $a$, multiplying its required gap
by $\omega$. Thus unbounded finite terminal stacks at one head
imply the lower bound $\omega^{\omega+\omega}$ by taking the
supremum. This is a carrier bound, not a claim about the literal
rank or about a sharp least carrier on which the relation exists.
