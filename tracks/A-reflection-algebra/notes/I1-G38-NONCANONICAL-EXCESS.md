# G38(b): a noncanonical certificate for the exact seven-row excess probe

**Answered affirmatively in Lean.** The literal rank-5 Clean probe
from [the excess barrier](I1-G35-EXCESS-CERTIFICATE-BARRIER.md)
has a `CleanRows.Sys` certificate in a countable well-order. It does
not need a spare overlap in the canonical full diagram.

Use the carrier omega+omega, implemented as the lexicographic sum
of two copies of the naturals. Write L(i) and R(i) for the two
kinds of points. The only active fact is

    [R(0), R(1), R(2), R(3), R(4), R(5)] / 2.

For a finite F below its top, take B strictly above all the indices
of left points in F. Fix left points. Send R(0), R(1) to L(B),
L(B+1), and every R(j) with j >= 2 to R(j-2). This is strictly
increasing on F and realizes each relevant backward pin. The only
other fact a test could have to preserve would have to use its own
excluded top R(5); there is none.

Place the base names 0,1,2 at L(0),L(1),L(2), then names 3,…,8
at R(0),…,R(5). The original base and four ordinary root rows
impose no requirements on the active language. The last row is
the exact singleton fact above. The list is definitionally the
same `cleanExcessProbe` as in the earlier note, not just a similar
shape. The Lean proof reconfirms rank existence through the usual
`clean_ranked_of_cert`. The existing independent raw calculation
still gives the exact value 5.

In fact `SingleChain.system` works for any one contiguous row in
the right half, of any given step: send the first s right indices
to consecutive left points beyond B and subtract s from every
remaining right index. This works in the **Clean active reflection
language**, not for arbitrary full `ImageSys` or completion.

## Strict distinction on the very same chart

On ordinals the six right points are omega through omega+5.
The full canonical diagram cannot have the step-2 fact on these
points. It would provide an actual high-view elementary map moving
omega to omega+2 while fixing everything below omega. The checked
critical-image bound forces the first image to be at least
omega+omega^omega, a contradiction. This is
`SingleChain.not_canonical_at_chart`, separate from the positive
noncanonical certificate.

Thus weak Clean certificate existence is strictly less demanding
than canonical fact existence **on this chart**. There could still
be a canonical certificate on another chart if the global G35
spare-overlap question has a positive answer; this proof says nothing
against that. The G38(a) ZFC overlap and clique problems remain open.
