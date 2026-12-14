# Rank with nested pointer and high windows

`ranked_of_layered_native` ranks native Mild tapes with the following
mixed demands. The high windows are packable and separated from one
another, but their hulls may lie *inside* pointer triple hulls. A high
window must fit between consecutive named pointer anchors; it cannot
contain an anchor. The low pointer triples may overlap in heads and
middles, but do not reuse a pointer roof as a head or middle. For
suitable high rows the two native middle pins are adjacent. No
auxiliary receiving tape, supplied windows, or limit on high width
or number of rows is an input.

Use a lexicographic stack over a canonical ternary system, with the same
locked high-row language in each slot above a distinguished bottom
anchor. Pointer facts use only anchors. A local shift fixes all anchors
and acts in its slot. A pointer shift acts on the finitely many slot
indices, copying each slot coordinate unchanged. It therefore preserves
*every tested high fact*, including those in the interior of the
pointer window, not just the endpoints. The bottom anchor is essential:
no point below the first pin in its own slot is inadvertently moved.
The locked middle gap is preserved in the lexicographic carrier because
any point between two points in one slot must lie in that same slot.

The native chart puts the upper anchor of each pointer immediately after
its middle in the canonical marked ladder. Between anchors it uses the
independently ranked high-window chart at the last marked slot. Thus a
pointer can span an unbounded number of suitable or even-excess windows.

The fixture `nested` is a literal valid **limit** tape. Its high
suitable row [4,5,6,7,8]/2 lies strictly inside the pointer hull
[3,9,10]. Lean checks that it is not Clean, violates the all-windows
separation hypothesis, and nevertheless has the literal raw rank.
This is real nesting of hulls, not arbitrary endpoint gluing, and it
does not supply interpolation at a high gap which really inserts a row.
