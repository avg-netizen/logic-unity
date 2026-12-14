# G32: unconditional canonical certificates of wide Clean ribbons

The disjoint-tail construction from
[I1-G32-DIAGRAM-GAME-CONDENSATION](I1-G32-DIAGRAM-GAME-CONDENSATION.md)
can be used in a valid tape, not just for isolated facts.
The result is a **CleanRows** certificate; all-row certificates of
these tapes are not asserted.

Fix m≥3. After the three base names, use a left block of m
consecutive names and a right block of m consecutive names:

    [3, ..., m+2]         [m+3, ..., 2m+2].

The tape has the ordinary two base rows. Every owner from 3
through m+3 has a root row. At right-block owner i≥m+4
take its row to be the first w names of each block, with
step w=i−(m+1). Hence these active rows have widths 6,8,…,2m,
all with head name 3. The tape is valid and Clean. There are
no active pointer triples in this family, and the base and
root rows require no facts in the Clean interface.

Choose a regular uncountable λ and a common tail of length m
in the expanded diagram on [0,λ+m−1]. Choose cut points u,v
from its club with 3<u and u+m−1<v. Map the left and right
name blocks to u,…,u+m−1 and v,…,v+m−1; assign the three
base names below u. Beyond these finite chart names one can
extend the map strictly increasingly, since v+ω<λ.
The elementary inclusion of the two collapsed tail hulls
gives a single map of high views at u+m−1 and v+m−1 fixing
everything below u and translating each tail point. Clip
this map to the last pin of each shorter row to get all the
active balanced even facts. Their compatibility is automatic:
they come from restrictions of **one** map. No independently
chosen reflected row or width bound is used by the rank proof.

Lean checks validity, cleanliness, certification from the
common-tail map, and the consequent rankedness, uniformly in m.
The ZFC supply of the tail map is the condensation argument
on paper. Apply the Lean certificate theorem after collapsing
the common ordinal carrier, or keep its finite chart and
facts in the ground virtual diagram. Ground well-foundedness
follows from countable-call-tree absoluteness. These are
actual wide Clean certificates with many active rows, not a
claim that general Clean patterns, odd suitable rows, or
general I-1 have been settled.
