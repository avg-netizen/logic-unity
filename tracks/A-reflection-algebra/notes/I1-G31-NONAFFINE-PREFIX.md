# G31: a virtual affine seed reaches the six-row p_init prefix

Lean checks the literal moves and the certificate transport. The
interpretation of the abstract orbit/certificate system in the modified
virtual system is a hand proof, as in I1-G31-VIRTUAL-CERTIFICATES.

**Actual prefix of Named.init.** Begin with its base, root and fourth
rows, and a final triangular caller [4,5,6]/1. Every row of this seed
has a single positive index displacement on the ordinary critical
orbit. Three M calls give:
1. The caller copies the fourth row to [0,1,2,3,5,6]/2.
2. This caller copies the second base row to [2,3,5,6]/1.
3. That caller gives the A-R990/G29 completion example. The completion
   inserts one point, and the first six rows are exactly
   `Named.init.dropLast`. The next row is [0,1,3,5,7,8]/2, **not**
   the final eight-entry step-three row of Named.init.

`ReflectionInitPrefix.init_dropLast_cert` carries the full
certificate through all three calls and takes that actual prefix.
It uses only the chain-scoped single-point interface. Thus failing
the affine-index test on the prefix did not make it unattainable
from an affine seed. The last excess row and full p_init certification
are not proved by this argument.

**Controls and generalization.** `ReflectionFullStars.cert_of_affine`
turns any valid affine chart into a full seed. `star_cert` obtains
every finite star's **full** certificate from one affine two-edge chain,
including twoLeaf, though `not_twoLeaf_affine` rules out an affine
chart for the full twoLeaf itself. `copyChild_cert` supplies an actual
transient's child which independently fails the affine test.
`completeChild_cert` exercises a different real M with a two-point
chain; `complete_chain` checks the inserted names are 2 and 3.
These checks do not test a deployed virtual model.

In the hand interpretation, any row with one positive index jump is
a virtual fact on the ordinary critical sequence: subtract the least
index from all its indices, restrict the appropriate ordinary
composition, and move its bounded ground formula by the subtracted
number of iterates. That construction supplies the affine seed; the
Lean transport shows exactly where the subsequent chart may leave
that common orbit. No Laver self-application or brute-force search is
needed for these prefixes.
