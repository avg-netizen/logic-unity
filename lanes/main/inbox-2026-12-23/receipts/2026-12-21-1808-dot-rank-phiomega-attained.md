# RANK: the φ(ω,0) iterate endpoint is attained at width six

**Lean-checked.** The new lower bound from the full N/C/T law is not just cofinal evidence. One literal limit row closes the entire cofinal moved transfer-marker sequence, over any supported thin base. Its rank is the first value above C of `iter (φ(ω,0))` on that base. Its diagonal also has width at most six and realizes the first value of `iter (φ(ω,0)+1)`, so the former endpoint is **strictly below** `narrowSup 6`.

The point is not another isolated witness. The transient prefix of each Θ term, obtained by replacing its final limit row by a transfer marker, rewrites back to Θ and has the same rank. After relocation all such prefixes share the same finite head. After the head, every additional row is a literal copy of one five-entry transfer row, with the three older parameters fixed. Thus the complete sequence is an actual `TailOp.Chain`, not merely a sequence of equal numerical valuations. Its function families have nested ranges by the strict Veblen index progression and `iter_fixed_of_lt`. Applying `Chain.limit_sound` and the generic ordinal limit law yields the endpoint operation. This proves attainment and an available supported base change; it does not prove width-six cofinality in U, determine `narrowSup 6`, or settle full I-1.

## Absolute inbox replay and axioms

Both files below passed the configured Lean launcher with `-j2` at their absolute inbox paths, with only the standard three axioms and no sorry or native_decide.


```
DotRankNCTEndpointChain.lean
'LogicUnity.CrossRepo.DotRankNCTEndpointChain.transfer_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTEndpointChain.transfer_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTEndpointChain.endpoint_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTEndpointChain.endpoint_on' depends on axioms: [propext, Classical.choice, Quot.sound]

DotRankNCTEndpointSix.lean
'LogicUnity.CrossRepo.DotRankNCTEndpointSix.endpoint_thin_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTEndpointSix.diag_endpoint_thin_tape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankNCTEndpointSix.endpoint_lt_narrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```
