# G35(b): high excess is already overlap, even in a rank-5 Clean tape

This separates balanced rows, excess rows, and raw rank. It is a
reduction of the remaining canonical-diagram problem, not an
unconditional suitable row.

## Exact cap distinction

A balanced row of length 2l at step l uses the last entry of the
left half as its source cap. The first image lies outside that cap;
this is why the unconditional disjoint-tail hull works.

An excess row of length 2l+2 uses index l+1 as source cap while
the first image lies at index l. The first image is strictly
inside the source, with an extra readable point. For l≥2 the
fact already uses high views. Clip at the first image to obtain
the exact overlap and hence a canonical suitable five-entry row.
Alternatively clip one point later, at the successor of the first
image. Preservation of immediate successor gives the normalized
six-entry fact [a,a+1,e,e+1,z,z+1]/2 with a→e→z, even if the
original excess was much wider. Conversely any high map with
that spare source point supplies the six-entry fact. These are
`high_excess_map`, `high_excess_six_core`, and
`excess_six_of_spare`.

The exceptional raw width-4 step-1 excess is not just a low-view
loophole. Its first image is strictly interior, so the old low
views already see all step-one facts at the new, smaller caps.
The generalized first-order clipping proof upgrades them to high
there. The exact overlap bound forces a gap after the first image,
so there is room to clip one successor later, still inside the old
low cap. Thus even this width-4 step-1 fact gives a spare overlap
and, in particular, a canonical suitable odd row
(`low_excess_implies_spare`, `low_excess_implies_suitable`).

## A direct separation of proof obligations, not of truth values

The Lean predicate `AstraA8.Clean` does allow high-head even excess.
Take the base and the four ordinary root rows at addresses 3–6,
then append [3,4,5,6,7,8]/2. Lean checks both Valid and Clean.
The actual M move copies just the root at address 5 and replaces
the terminal excess row by a fifth ordinary root. The raw forest
rank is 5, so this concrete tape already has rank 5 unconditionally.

For this very tape, a Clean certificate in the **particular
canonical all-row ordinal system** is equivalent to the existence
of a high spare-point overlap. The forward direction reads the
last active fact. The reverse takes the normalized six-point
chart; the base and roots impose no active facts. This is checked
as `cleanExcessProbe_cert_iff_spare`. Thus a proposed universal
canonical-certification theorem for all Clean tapes would solve
G35(b) even on a tiny tape whose *rank* requires no such result.
It is important not to infer a lower bound on rank existence from
this barrier to one sufficient certification method, or to treat
the now-complete balanced ribbons as all even active rows.
