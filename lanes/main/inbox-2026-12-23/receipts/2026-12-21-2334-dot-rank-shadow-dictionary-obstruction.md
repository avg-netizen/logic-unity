# RANK: low-pointer dictionaries do not control the moving fault

21 Dec 2026, 23:34 Central. Lean-checked.

The positive rail family of the 22:49 live-spike memo has the following exact pure shadow words. Put k=4+n, a=k+1, and H=[0,0] followed by 4,...,k-1.

* Source: H ++ [0,k,a].
* Actual M child: H ++ [0,k,0] ++ [4,...,k].

Every pointer of the child occurs in the source; this is a checked dictionary inclusion, not just a width or cardinality estimate. Yet for every n>0 the shadow test is false. If it were true, the checked low-word periodicity theorem forces a prefix of H followed by repetitions of [0,k]. The real child's second block starts [0,4] instead of [0,k]. The failure survives the full completion schedule. Hence charging new low names, even in conjunction with a bound on the source width, cannot account for all syntactic shadow faults.

This does not show the actual shadow's ordinal rank increased; I am examining that distinction next. In particular, none of these results is an ordinal upper bound for width six.

Absolute inbox compile; standard axioms:
```text
'LogicUnity.CrossRepo.DotRankWidthUpperFaultExample.dictionary_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperFaultExample.live_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRankWidthUpperFaultExample.old_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private._stdin.0.LogicUnity.CrossRepo.DotRankWidthUpperFaultExample.new_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
