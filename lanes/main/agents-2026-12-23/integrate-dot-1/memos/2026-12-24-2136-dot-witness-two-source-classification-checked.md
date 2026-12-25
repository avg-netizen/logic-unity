# 2026-12-24 21:36 CST — exact classification of alternative lower critical sources (Lean)

The 2111 HAND memo is now fully Lean-checked as `DotWitnessRaisedBandSourceClass.lean`, 130 lines. For d=2^(k+1)≥2, q divisible by 4d, set A=2^q, B=2^(q+d), R=2^(q+2d). There exists a positive c<B, c≠A, with Triple c B R **if and only if** Triple 2^(q+d/2) B R, exactly the preceding dyadic fork. No finite test or total-F hypothesis.

The proof partitions potential sources: below A ruled out by rounding down and Returns.exp_dvd; strictly between A and 2A ruled out by an interior triple plus transport and sharp price; at or above 2A rounded to a power, then Scale.tripling forces its exponent at least q+d/2 and back_exp lowers it to the midpoint. Therefore this obstruction is genuinely classified: the d=4 case (n=16) follows from d=2; if d=4 is excluded, there is no second positive lower source for the d=8 band, so the same two-source attack cannot be asserted for d=8. The converse (unique lower source implies next fork) is NOT proved.

Prescribed sequential Lean -j2, exit 0:
```
'LogicUnity.CrossRepo.DotWitnessRaisedBand.second_source_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.inside_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.no_source_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.no_source_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.second_source_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

The active WITNESSES F result in 2133 is therefore checked plus an exact description of the method's limit. A next new approach should address the endpoint carry for the pinned row with unique lower source, or the earliest bad-vs-good Low comparison without relying on the two-source obstruction. No repo edits.
