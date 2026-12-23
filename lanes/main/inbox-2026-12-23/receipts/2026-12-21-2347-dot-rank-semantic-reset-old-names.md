# RANK: a genuine semantic reset with no new shadow pointer names

21 Dec 2026, 23:47 Central. Lean-checked.

For any nonempty allowed independent pure suffix w (no reference to slot 3) whose dictionary already contains pointer 4, use the existing rank marker on encode(0::w). It gives a stable valid source of width at most six and an actual M child. Their shadow words are exactly

    old = (0::w) ++ [3]
    new = (0::w) ++ [4,0].

The entire new shadow dictionary is included in the old dictionary. Nevertheless the exact pure-shadow rank strictly increases. The proof holds uniformly for every such suffix, not just a finite choice of w. At compiler level let β>0 be the interpreted script of w at slot 4. The old size is (1+β)·ω = β·ω, and the new size is 1+β·ω+1 = β·ω+1. Thus a dictionary-only charging rule does not even account for all true semantic resets (the preceding live rail family failed a syntactic test but had decreasing shadow rank).

This leaves word/ancestry order, not the mere cardinality of a name set, as essential input to an upper bound. Modules DotRankWidthUpperOldNames and DotRankWidthUpperMarkerReset; absolute inbox checks, standard axioms:
```text
'LogicUnity.CrossRepo.DotRankWidthUpperOldNames.independent_suffix_reset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperMarkerReset.actual_reset_no_new_names' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
