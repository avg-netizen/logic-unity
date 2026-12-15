# Literal last-cardinal comparison needs local charts

Component 12, Candidate A, first copied limit. This complements the
observer condition: it tests the *actual raw last names* rather than
assigning application labels freely.

The literal first limit has last name 5. The corresponding root
patterns after dyadic copying have last name 2^(m+1)+3. Thus a single
monotone absolute interpretation of names cannot make the last
cardinal go down on each copy. Even separate strictly increasing
charts fail if the parent and the child agree on name 5: the larger
children already exceed it. This is an actual transport obstruction,
not a failure of there being enough formal ordinals.

If all root-chain names are placed in a strictly increasing chart θ,
any cap that bounds the literal dyadic children has to be at least
θ(4)+ω. This follows by iterating the strict successor spacing and
using cofinality of the dyadic counts. No ordinal rank or rank lookup
is used to choose the bound.

The gap is sharp for the natural root chart. The parent and its next
root use a local chart coinciding with the root chart up through pin
4 and sending names 5 and 6 to ω and ω+1, respectively. Last-cardinal
comparison in these charts thus handles the entire dyadic family,
the root successors, and the actual successor out of the ω+1 tape.

This is a last-cardinal comparison, not a joint realization by
embeddings, not a construction of the Qi semantic order on full
Candidate A, and not an application witness for the equal-cardinal
case. The first-cut finite-block application example did not enforce
last-cardinal transport. To advance the bridge, check the same local
transport on a literal double nesting, with the shared prefix fixed
and the newly copied occurrence names related by the actual copy maps.
Then find a realization-compatible guard for the equal-cardinal case.

Verification: AppTopChart.lean, pinned Lean 4.32.0-rc1, six printed
declarations with standard axioms only.
