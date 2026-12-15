# Application order: the first cut works, and the next edge locates its limit

**Scope:** Candidate A, programme components 4 and 12. This is a test on literal
Qi calls, not a solution to rank existence or to the comparison with Laver's F.

## Positive test: the first limit

Adjoin one new label above all the finite-stage labels from AppTopFinite,
without adding application edges within that new stratum. Finite labels
keep their former order and bound. The new label has exact height ω:
every predecessor has finite height, and the root chain below it forces
arbitrarily large finite heights.

The label of the n-th literal root pattern uses stage floor(n/2)+2.
At n=2k it uses g·g and at n=2k+1 it uses g, both active at stage k+2.
Thus the actual successor call from root 2k+1 to root 2k is represented
by same-top application. The other successor edges move down one block.
The literal dyadic children of the first limit all have these labels,
and their actual calls are preserved. No raw ordinal rank is used to
choose the root labels, and no equality is claimed for their heights
in the full label space.

## Two boundaries

* The first limit with one more root row (0,1,2,5,6)/2 has rank ω+1
  and literally calls the first limit. No assignment to the one-cut
  order can preserve that edge together with the dyadic children and
  all root-chain edges. Any label for the first limit must have bound
  ω, while every label available to its successor has bound at most ω.
* Giving a limit stratum unrestricted same-top application instead of
  no application does not work either. Right multiplication by g
  produces the infinite descending orbit g, g·g, (g·g)·g, and so on.
  Every term in this orbit is nonzero at an explicitly available finite
  coordinate. The failure does not depend on all terms having levels,
  on identifying terms, or on allowing arbitrary right arguments.

The next structural test is a comparison that supports the **literal call
out of the ω+1 pattern and genuinely nested limit copying**, and uses
application only with a witness that makes the comparison descend.
Repeatedly adding isolated formal tops without accounting for new copy
behavior is not evidence for an application-based bridge.

**Verification:** AppTopLimit.lean checked with pinned Lean 4.32.0-rc1,
reusing verified imports and compiling AppTopFinite in a temporary build
area. Ten printed declarations use only standard axioms; no sorry,
native_decide, or new axioms.
