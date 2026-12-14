# G32: what the constructible successor-level proposal actually requires

**Proved on paper.** This addresses the specific proposal to use
prenex Σ₁ maps $L_{e+1}\to L_{c+1}$ with endpoint and critical-point
pins. It is not a no-go theorem for other recursive reflectors or
for finite positive diagram reflection.

## 1. The successor pad recovers full first-order elementarity

Let $M,N$ be nonempty transitive sets, and write $M^+=\operatorname{Def}(M)$,
$N^+=\operatorname{Def}(N)$; Def uses first-order formulas with finite
parameters. These are the [successor steps in the constructible hierarchy](https://euclid.colorado.edu/~monkd/jech.pdf#page=174).
A prenex Σ₁ elementary embedding $J:M^+\to N^+$ is exactly the
unique Def extension of an ordinary elementary embedding $j:M\to N$.
Here Σ₁ means an unbounded existential block followed by a bounded
formula, with agreement in both directions. This formulation does not
assume Collection in the successor levels.

**Restriction.** Within $M^+$, the unique greatest element under
inclusion is $M$ itself: it is definable over $M$ and all elements
of $M^+$ are subsets of it. The defining formula
$\forall y\,(y\subseteq z)$ is Π₁, so $J(M)=N$. Every formula over
$M$ can be relativized to the parameter $M$; the resulting formula
in $M^+$ is bounded. Applying bounded elementarity proves full
elementarity of $j=J|M$.

**Extension.** For $X\in M^+$ defined by a formula
$\varphi(x,\vec p)$ over $M$, define $J(X)$ using
$\varphi(x,j(\vec p))$ over $N$. Agreement of two defining formulas
is a first-order assertion over $M$, so the extension is well-defined.
It extends $j$, since for $X\in M$ one can use the definition
$x\in X$. To check the bounded matrix of a prenex Σ₁ formula with
defined subsets as arguments, translate it into a first-order
formula over $M$. Equality compares defining predicates on every
element. To express $X\in Y$, say that some element of $M$ has
exactly the elements of $X$ and satisfies the defining predicate
of $Y$. For a bounded quantifier over $X$, quantify over $M$
and restrict to its defining predicate. Thus, once the defining
formulas for the witnesses are fixed, the existential block over
$M^+$ becomes the existence of their finite parameter tuples in
$M$. For the forward direction, take the witness formula codes
from $M^+$; for the backward direction, take them from $N^+$.
For each such finite choice, elementarity of $j$ supplies the
appropriate parameter tuples. This establishes agreement without
asserting a truth predicate for the entire successor level.
Uniqueness follows by transporting the bounded formula saying that
$X$ is defined by $\varphi$ relativized to $M$, again with $M$
as a parameter.

For $M=L_e$ and $N=L_c$, this extension sends $e$ to $c$:
the ordinals of the predecessor are the subset defined by “is an
ordinal.” All pins strictly below $e$, including the critical
point if it is below $e$, are preserved by the equivalence. The
endpoint pin does not cost any extra hypothesis. This argument also
holds for maps existing in a forcing extension: definability of
subsets with finite parameters over a fixed ground set structure
is unchanged there.

## 2. Consecutive leaves force a rich internal critical point

Suppose $a<b<c<d$, and the proposed witnesses of the two triples
$[a,b,c]$ and $[a,c,d]$ exist. By §1 they restrict to full
elementary maps

$$
  j_0:L_b\to L_c,\qquad j_1:L_c\to L_d,
  \qquad \operatorname{crit}(j_0)=\operatorname{crit}(j_1)=a,
  \qquad j_0(a)=b,\quad j_1(a)=c .
$$

Two observations give a test of candidate hulls.

1. **Pinned unary reflection.** For every first-order formula
   $P(x,\vec p)$ with ordinal parameters $\vec p<a$, if
   $L_c\models P(a,\vec p)$, then the $P$-points are cofinal
   below $a$ in $L_c$. For any $q<a$ the target $L_c$ sees
   a $P$-point in $(q,b)$, namely $a$. Pull the existential
   assertion back through $j_0$ to obtain $q<x<a$ in $L_b$.
   Because $x$ and the parameters are fixed by $j_0$, the same
   $P(x,\vec p)$ holds in $L_c$. The same $x$ witnesses
   cofinality in $L_b$. Taking finite conjunctions, every
   finite fragment of the pointed first-order type is realized
   cofinally below $a$; no assertion that the whole type has
   another realization is needed.
2. **Internal regularity at the critical point.** In $L_c$ there can
   be no cofinal $f:\gamma\to a$ for $\gamma<a$. Otherwise
   bounded elementarity makes $j_1(f):\gamma\to c$ cofinal,
   while all its inputs and every original output are fixed by
   $j_1$, so its range is bounded by $a<c$. The critical
   ordinal is a nonzero limit, since zero and a successor of a
   fixed ordinal are fixed. This is a statement about witnesses
   *in $L_c$*, not regularity in V.

Let $P_0(x)$ say that $x$ is an infinite limit ordinal with no
cofinal function from a smaller ordinal in the given level.
Define $P_{n+1}(x)$ to say $P_n(x)$ and that $P_n$-points are
cofinal below $x$. By (2), $L_c\models P_0(a)$. Applying (1)
successively gives $L_c\models P_n(a)$ for every finite $n$.
This is an internal iterated-limit requirement, not a claim that
$a$ is inaccessible or uncountable in the ambient universe.

In particular, a construction in which $a$ is the first internally
uncountable ordinal of $L_b$ cannot work for these two triples.
The first embedding would make $b$ the first internally
uncountable ordinal of $L_c$, so the infinite ordinal $a<b$
would have an internal countable enumeration there, contradicting
(2). This rules out the standard first-uncountable condensation
witness as the first half of the proposed construction, not all
staggered hulls or the canonical recursive ternary reflector.

## Next decision

Replacing full elementary maps by successor-level Σ₁ maps alone
does not give a weaker mechanism for the pinned predecessor
structures. To use constructible models, either supply critical
points with the above internal reflection or change the interface
(for example, use positive diagrams in the enriched ordinal
structure, without the successor membership pad). No pure-ZFC
two-leaf certificate follows here.

**Lean status.** ReflectionPinnedType checks the first-order
finite-type transport and the iteration through every finite derivative
for an arbitrary relation symbol and pinned lower cut. In particular,
finite_type_cofinal transports a whole finite fragment jointly, and
all_derivatives does not assume a common realization of an infinite
type. The Def-level identification and internal cofinal map argument
above remain proofs on paper.
