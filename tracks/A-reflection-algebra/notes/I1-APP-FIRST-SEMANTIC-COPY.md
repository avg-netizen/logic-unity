# A genuine same-cap application comparison for the first literal copy gate

Candidate A, component 12. This adds a Lean-checked instance of
Qi's semantic copy construction (Definition 2.18 and Lemma 2.19,
[arXiv:2501.06733v5](https://arxiv.org/abs/2501.06733v5)).
The earlier chart construction was an order-only simulation;
in the semantic construction a positive E-call **retains** the cap,
and the descent is by genuine application, not by lowering the cap.

A ribbon records a sequence of actual root witnesses and its last
word. An embedding h with critical point U fixes the first three pins
below U. If h sends U to the current cap and that cap to the next
one, transport the entire ribbon using h and append the result.
The seam is exact and the new last word is h applied to the old one.

If J reads the step-three last row, a source lining of length m
supplies each such h as J·l, with l the appropriate lining witness.
The resulting ribbon has 2^m times the original length and ends
at exactly the image by J of the source lining's endpoint.
When m>0 its last word is (J·l)·prev. In the first literal limit,
it has 2^m roots, agreeing with the actual raw evaluator; both
intermediate and final words have critical point below the original
cap, and each of the two comparisons is true application at that cap.

With the additional ordinary-composition laws, the first gate and
its base lining can be constructed for every positive finite input
by explicit generator modification and ordinary square/cube. The
realization may depend on the input: this gives neither an ω-lining
in one realization nor a global proof of rank existence. The checked
fixed-cap observer lemma explains why one finite stage active on
*all* words with critical point below the cap would guard this
application stratum. Its hypothesis is not supplied by the
construction and is not assumed at an arbitrary limit cap.

Next target: transport the **two-row** semantic block, including
its non-root final row, through both literal gates; recover the
shared endpoints and true same-cap words without needing a new
ordinal chart for each event. Lean 4.32.0-rc1 checked this module;
six printed declarations use only standard axioms.
