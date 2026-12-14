# General I-1: admitting suitable high rows without a completion axiom

This is a new rank-certificate theorem in Lean, with a concrete
well-founded system that meets it on a tape outside Clean. It is
not a general completion theorem or another spacer transport.

Replace Clean's prohibition of suitable high-head rows by a weaker
syntactic condition: each row above the base is an ordinary root,
a canonical forest limit, or an arbitrary high-head raw row.
Keep the original active reflection certificate. Require in
addition that for every suitable **active** fact its two
completion pins are adjacent in the certificate order: there is
no point strictly between them. There is no condition of this kind
on an even fact or a pointer triple.

The key implication runs from the ordinal chart to the native names.
If a valid certified suitable row had a native name strictly between
its two completion pins, strict chart monotonicity would put a point
strictly between the corresponding ordinal pins. Thus the native
completion gap is empty. The decreasing predecessor chain has
nothing to insert, and this remains the case under right extension
of the tape. Ordinary roots have the original adjacent base gap,
and ordinary limits are even.

For an actual M start with its literal **Copied** child, before
asking what completion does. The high-head reflection proof already
supplies a new certificate for this child with smaller top. The
weaker row condition is preserved by the permitted remapping, so
the new certificate itself forces every suitable gap in the child
to be empty. Consequently this actual M equals the certified Copy.
This is not an assumption that arbitrary copies preserve numerical
adjacency. Every E child carries a smaller certificate by the
unchanged block-copy proof. Transfinite induction applies to all
the literal calls. The resulting theorem is `Locked.ranked_of_locked`.

The first example has base, three ordinary roots, and the terminal
high suitable row `[3,4,5,6,7]/2`. The singleton active window at
the first five right points of omega+omega has adjacent middle
pins. Lean checks literal validity, the weaker row condition, the
certificate, rank existence through the new theorem, and **not Clean**.
The same `lockedSingle` construction works for any one contiguous
window with its prescribed positive step when suitable. This only
demonstrates that the new certificate interface is inhabited on
genuinely high suitable data; it is not an exact rank computation.

**Remaining wall:** if a suitable row has a genuine completion gap,
the argument does not provide points for its images. It does not
prove the rank of every Mild tape or any canonical overlapping fact.
