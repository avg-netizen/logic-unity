# G32: a suitable odd row needs exactly one overlapping pin map

Let a<e<c. Suppose a high elementary diagram map from [0,e]
to [0,c] fixes every ordinal below a, sends a to **the source
cap e**, and sends e to c. Then the actual canonical fact

    [a, a+1, e, e+1, c] / 2

holds. The critical-displacement lemma makes room for a+1<e.
Elementary order maps preserve successors: any point strictly
between the images of two adjacent points would pull back to a
point between the original adjacent points. Thus a+1 maps to
e+1<c. These are exactly the three pins of the suitable row.

Conversely, the witness for any suitable odd fact of width
2l+1 (l≥2) sends its head a to its shared middle e, and that
source cap to its top c. So at the **same three anchors** every
suitable row has the above five-entry core. Lean checks
`suitable_five_of_one_overlap` and `suitable_five_core`. This
does not say that arbitrary original tape positions can be
replaced by ordinal successors: it identifies the exact raw
existence target in the canonical full diagram.

## A smaller conditional supplier, not a ZFC solution

One pair-Chang hull suffices for this particular overlapping
fact; no triple-Chang window or iteration of hulls is needed.
Use the actual ordinal profile of
[I1-G32-CHANG-DIAGRAM-ORBITS](I1-G32-CHANG-DIAGRAM-ORBITS.md),
§§1–2, for CC₂: in a sufficiently reflected rank segment use
a hull H with |H∩ω₂|=ω₁ and |H∩ω₁|=ω. Its uncollapse
fixes ordinals below γ, sends γ=otp(H∩ω₁) to ω₁, and sends
otp(H∩ω₂)=ω₁ to ω₂. The order-type assertion uses the internal
enumerations of each proper ω₂-segment by ω₁; cardinalities
alone would not specify the ordinals.

Absoluteness of the virtual diagram in the transitive collapse
then restricts this uncollapse to a high elementary diagram map
from [0,ω₁] to [0,ω₂]. The theorem above supplies
[γ,γ+1,ω₁,ω₁+1,ω₂]/2. This step about forming and interpreting
the hull is paper set theory. It does not supply a full
twoLeaf certificate or an unconditional overlap. The precise
ZFC target is one high map with its critical image equal to
its source cap; maps with large disjoint tails still do not
supply it.
