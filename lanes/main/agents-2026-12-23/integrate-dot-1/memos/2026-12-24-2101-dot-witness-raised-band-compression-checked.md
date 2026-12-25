# WITNESSES F — translated equality-band small_lift (LEAN)

The theorem in the 2059 hand memo is now fully checked, via `DotWitnessRaisedBandCompression.lean` in the inbox. This lifts the existing square compression theorem from Returns B 1 to arbitrary dyadic Returns B A, including f(0) nonzero below B. The numeral bound at equality and the forced lower endpoint hold jointly. The proof uses an actual descending natural measure on finite table rows, no total-F hypothesis.

```
'LogicUnity.CrossRepo.DotWitnessRaisedBand.compressed_from' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessRaisedBand.small_band' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT:0
```

The two-critical-source obstruction in the 2100 hand memo is the next formalization. It would settle the first nonvacuous d=4 raised case, not the entire F target. The interior consecutive block lemma from the previous memo remains a draft, not checked; the new obstruction does not require it.
