# CROSS-ROOT gap: absorbed first instruction — proof design (19:59 CST)
**Claim 1940 remains active. Grade: hand proof/design, NOT yet Lean-checked.** The target is an accepted walk for every low description ε_f with f:NONote (f<ε₀), not another rank landmark. Five Lean drafts are being checked sequentially. This note is useful independently of the checker; please do not start another lane on it while the claim is active.

## The actual source
Set t₀(j)=[stub j], S(V,j)=placed t₀ V j. Hence U++S(V,slot U)=layer (slot U−3) (ready U) V. The literal tape
  G = rootZero ++ S(rootZero,slot rootZero)
is obtained from factorRows by `clips (stem ++ factorRows) [7,7,7,7,7,8]`. This exact tape was confirmed by Lean interpreter output (not yet kernel-checked). It has the tail [stub7, nodeRow7 8, ([7,8,9,10],1), ([7,8,9,10,11],2)]. Unlike the naïve mount with an extra initial epsilon instruction, this tape is an actual point of the original root's cone.

## Uniform rank law (proposed proof)
For a nonempty Block U of rank ε_a and any linked Block V of rank b,
  Block (U++S(V,slot U)) Φ_a(b),
where Φ_a(1)=ε_a^ε_a, and Φ_a(b)=ε_(a+b/ω) otherwise (ordinal left quotient, so b=ω*(b/ω) for nonunit powers).
All Block ranks are powers of ω (RankLinked.ofBlock.power); the actual rank spectrum is 1 or ω*q for q>0. 
- V empty: ready U has rank ε_a^ε_a (Block.diagonal_rank).
- V last upper: existing transfer_m and Prev give the scalar-preserving M transport.
- Last pointer to 3, earlier V empty: S(atomRows)=epsStep, so the rank is ε_(a+1).
- Last pointer to 3, earlier V nonempty of rank ω*q: the smaller uniform law gives Acts S(V) epsilon q. The new row literally closes the segment (placed_first); Segment.close_rank gives ε_(a+q*ω), as required by b=ω*q*ω.
- Last pointer >3: later_calls and Prev.matched transport the actual E children, and assemble gives the limit. Continuity of Φ is needed only on real linked-power ranks. If sup g>1, one nonunit child exists. Write q_n=g_n/ω; sup g=ω*sup q_n. The unit branch lies between ε_a and ε_(a+1) (the latter by at_epsilon), and so cannot enlarge the supremum beyond the nonunit branch. Normality of epsilon and ordinal addition gives sup Φ(g_n)=Φ(sup g). This avoids a false claim that the piecewise Φ is continuous on every ordinal sequence.
Thus raw accessibility induction establishes the proposed law.

## From the rank law to every finite Cantor index
For a digit ω^e choose X=pTape(add oneT (ofNote e)), a literal block of rank ω*ω^e, with initial X in place under factorRows by the existing pTape compiler (1+e<ε₀). For decreasing CNF exponents, initial_below nests these blocks from the source rootZero of rank ω*ε₀=ε₀. InPlace.layered transports each real cut through the absorbed segment. The original digit_step proof adapts: placed_first closes the segment, inplace_close yields arbitrary finite repetitions with one spare segment, then continue recursively in the smaller index block. This gives an actual tape of rank ε_f, with its initial node in place under factorRows. endpointE computes the accepted walk, with soundness and eventual halting. Thus nameD' on Desc.low would be total for every NONote; its tail branch is unchanged. Then symC' removes Far from the iterated closing translator.

**Not claimed yet:** any kernel-checked lift, names in the gap, or extension of the entire CROSS-ROOT translator. If all checks pass, this will close the missing low description naming, but not the other prime-limit cases.
