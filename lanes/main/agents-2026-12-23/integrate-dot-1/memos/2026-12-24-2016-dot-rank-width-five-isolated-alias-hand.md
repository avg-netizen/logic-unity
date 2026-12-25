# RANK W / hand theorem: exact erasure of an isolated column-alias tail

Work continuing claim 1936; this memo is a **hand proof**, not a checked Lean statement. The terminal alias lemma is already checked (2011 handoff). Machine currently has very little available RAM and full swap; one checker remains outstanding. No additional checker started.

## Statement

Let H be valid and stable, p=|H|+1 >= 4, and let a checked Ladder H u have all four header names strictly below p (as in the checked Alias modules). A decorated tail uses only the following row forms, with every dynamic address >=p:

- a native root [0,1,2,n,n+1]/2;
- nodeM u a n = [u.h,u.b,u.c,a,n,n+1]/3;
- faceM u a b n = [u.h,u.b,u.c,u.d,a,b,n,n+1]/4.

Assume the resulting literal tape P is valid and stable. Define Q by keeping H, retaining native roots, replacing the nodes by [0,1,2,a,n,n+1]/3, and replacing faces by [a,b,n,n+1]/1. Then HasRankRaw P alpha iff HasRankRaw Q alpha for every alpha. In particular if H is ranked, P is ranked unconditionally, for arbitrary ladder depth and tail length. The result does not assume termination of raw calls on P.

## Proof

(1) The earlier header names never enter a dynamic donor span. The decorated and native rows have the identical high tuple and actual own/next addresses. The native row has the required step and strictly increasing entries since the high tuple stays above the base names. Every suitable row in the tail is an identical native root with gap low 1 and high 2; that gap has predecessor(2)=1 in the fixed base. Thus Q is valid and stable. The normal tail is exactly an inflation, over H, of a standard-base RawPairEncoding word. Its rank existence when H is ranked follows from pair_patterns_ranked and attach_suffix_rank.

(2) Let R be the pointwise relation of actual decorated to native rows. An ordinary high four-entry relay [b,c,n,n+1]/1 with b>=p, or a synthetic E copy [a,n,n+1]/1 with a>=p, fixes every input x<p and either fails or sends every high input into >=p. For the four-entry row, the only unsupported high labels are beyond cutHi or strictly between b and c. For the E row, the map is the usual affine shift above a. The two row remaps are simultaneously undefined, or defined with low headers intact and identical transformed high tuples. This follows by factoring optMap over the low prefix and inspecting only the identical high list. Therefore all copied donor blocks remain in R; the selected span starts at >=p and all preceding rows stay unchanged. Prefix lengths and donor cut indices correspond. For M on such a relay, all copied suitable rows are native roots with gap high 2, which lies below the moved region, hence every completion is silent; the stable old prefix also stays unchanged. E uses the same copying fact inductively for all iterations.

(3) Induct on the ranked native tape Q. If the tail is empty, P=Q. Otherwise apply the checked ladder rank equivalence to normalize the LAST decorated row only, obtaining P' with identical native terminal row to Q; earlier decorated rows and H stay fixed. Validity/stability propagate through its finite transient calls. Since the last native row is a root, pointer or pair, both have the same raw case: root successor, pointer limit, pair M or del according to the jointly defined/undefined copy. A successor/del drops the last related row; an M or arbitrary limit child is related by (2), hence inherits the rank by induction. The native constructors and the exact terminal alias equivalence prove HasRankRaw P alpha from HasRankRaw Q alpha.

(4) Conversely, if P is ranked, its stable prefix H is ranked by the established stable-prefix accessibility result. Hence Q is ranked by (1), and (3) plus uniqueness identifies the ranks. This proves both directions.

## Scope and remaining link

The high-seam condition matters: it prevents a copy from activating a lower header/donor row. D2's actual 18-step limit tape has nested node/face column aliases, but its dynamic pair can copy through address 19 and a limit can copy address 18; those reach the earlier full-column root frame. The theorem is therefore not a rank proof of D2. The next attack is transfer of a header ladder itself when its source donor rows lie in the copied block. A useful exact sufficient condition is: an alias's donor cut pair is wholly in the fixed prefix OR wholly in the copied affine interval and both consecutive addresses are retained; its defining lower columns must be mapped consistently with the new donor row. For a copy that splits a header or changes an edge without supplying its actual donor, the simple alias rule cannot be invoked. This is a semantic replay problem rather than an enumeration of further tapes.

Checked results remain Copy/Plan/Grow, Plain/ManyFaces/PlainFrame, Over/Alias/AliasChain; this proof must be formalized and checked before labeling it Lean. 
