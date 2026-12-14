# G36: the finite-table target for Laver F, and the known n-huge bound

## The arithmetic target is to make one word nonzero

Let A_m be the ordinary finite Laver table with its identity
represented by residue 0. Take the right-nested words
u_0=1 and u_(r+1)=1·u_r. Write [u_r]_m for evaluation in A_m.
Reduction to A_m from A_(m+1) is a homomorphism, so nonzero at
one level implies nonzero at every larger level.

[Dougherty–Jech, Theorem 4.4(vii) and §9][DJ] identify the
totality question with the arithmetic assertion

    ∀ r ∃ m, [u_r]_m ≠ 0.

On input r, search for the first such m; F(r)=m−1. There is
no separate search for all embeddings. The equality with Qi's
F is a theorem, not a choice of growth scale: Dougherty–Jech
§§7–9 identify the induced ordinal action of 1 and show that
this level counts exactly the number of critical points
strictly below κ_r. [Qi §1][Qi] uses that count. Composition
does not add new critical points: the critical point of a
composition is the smaller of the two critical points, and
the paper's application algebra already supplies them.

Thus the exact bridge still missing **for our hypotheses** is,
for a given r, one certified finite table separation of u_r
from 0. A candidate reduction from raw BLPs only needs to give
a terminating procedure that supplies a level with that
inequality, or a bound on the first such level. It does not
need to construct the entire membership algebra. Qi's lined
lower bounds put many points below κ_r under I3, but are not
upper bounds on the first nonzero level.

## A known nonvirtual upper bound, not something this work proves

[Dougherty–Jech, §9 immediately after Theorem 9.1][DJ] explicitly
record the level-by-level conclusion: a k-huge embedding gives
a finite table with [u_k]≠0. In particular the ordinary
finite n-huge scheme already gives totality of this F, without
assuming I3. This published bound applies to the same F by
the identification above. It is important not to use the
broader “no weaker axiom system” wording in the introduction of
[Qi v5][Qi] as the statement of the known upper bound. No proof
of totality from the much weaker finite *virtual* n-huge*
scheme or from finite iterability follows from that citation.

## What breaks when importing the classical theorem

A virtual rank map has **ground** V_α as its source, but the
map itself is in the collapse extension. To form Laver
application a·b, one applies a to the **set coding the
restriction of b** on a bounded rank. The fact that the
elements of this graph lie in the ground does not put the
graph in the ground domain of a. In the shifted finite
ultrapower construction one has actual maps, but the smaller
transitive membership models likewise need not contain a
graph merely because they contain its individual pairs.
Availability of the canonical ordinal table uses a different
bounded certificate inside those models. It does not establish
amenability for application graphs. Simply substituting the
virtual or shifted maps into the cited theorem is unjustified.

This is a missing bridge, not an impossibility result. For a
genuine weakening one can try to isolate exactly the finite
applications used in the nonvirtual proof and give acceptable
codes for those graphs, or bypass application and obtain the
one finite table separation directly. No claim about the
totality of the separate Laver-table-yarn functions follows.

[DJ]: https://arxiv.org/pdf/math/9209202
[Qi]: https://arxiv.org/html/2501.06733v5
