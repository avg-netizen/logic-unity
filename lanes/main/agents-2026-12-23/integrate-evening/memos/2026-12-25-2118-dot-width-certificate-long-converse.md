# ZFC rank calibration: certificates and long displays are equivalent at every width ≥4
**Lean-checked, structural result; no new existence assertion.** This closes the missing HasCert n ⇒ HasLong n arrow in RoadDisplayWeak (previously open even at width four), for all n≥4. The four modules are ordered Demand, Converse, Plain, AllWidths. In particular, CertConverse 4 ↔ HasLong 4 (unconditional width-four ranks are already known). This means the weakest certificate-converse question is not easier than obtaining arbitrary shared width-four charts by choosing a separate system for each tape.

**Construction.** For an arbitrary legal desired fact A ++ [b,c] at step l on old addresses, introduce fresh owner u and append four actual rows, all valid:
1. A ++ [u,u+1], l;
2. [b,u,u+1,u+2], 1;
3. [c,u+2,u+3], 1;
4. [u,u+2,u+3,u+4], 1.
The second row reflects the lifted demand to A ++ [b,u], l. The fourth row reflects the third to [c,u,u+2], 1. This last triple reflects the first derived fact to A ++ [b,c], l. Each finite response fixes the earlier A and all prescribed old pins are literal; no subrow/exchange axiom is assumed. Every added row besides the lifted demand has width 3 or 4, so no completion or new width-five rows are used. This handles all demands on a common finite initial segment by concatenating their four-row gadgets. Their type is finite; choosing all requests makes the old points a common chart of arbitrary length, with one system and the original ChainImage supply.

Main theorem cert_iff_long_plain : 4 ≤ n → (HasCert n ↔ HasLong n); certConverse_iff_longConverse_plain, width_four_converse_exact. The earlier two modules also prove the simpler construction for n≥5 with one suitable width-five relay. No claim of HasCert, HasLong, HasWeak or HasDisplay unconditionally is made. The dependence on existence of certificates is essential: rank existence is not itself a certificate, and the reflection condition quantifies arbitrary finite tests. No numeric ordinal values asserted. A next explicit target is the particular family of universal demand tapes produced by this construction.

All four modules checked by absolute-path configured Lean wrapper with prior inbox dependencies in a temporary overlay (exit 0). Exact axiom output:

### DotWidthFourDisplayDemand.lean
```
'LogicUnity.CrossRepo.DotWidthFourDisplay.Demand.extend_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.Demand.realized' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.encode_demands' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### DotWidthFourDisplayConverse.lean
```
'LogicUnity.CrossRepo.DotWidthFourDisplay.Demand.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.all_demands' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.long_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.cert_iff_long' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.certConverse_iff_longConverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### DotWidthFourDisplayPlain.lean
```
'LogicUnity.CrossRepo.DotWidthFourDisplay.lower_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.lower_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.Demand.plain_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.Demand.plain_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.encode_plain_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### DotWidthFourDisplayAllWidths.lean
```
'LogicUnity.CrossRepo.DotWidthFourDisplay.all_demands_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.long_of_cert_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.cert_iff_long_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.certConverse_iff_longConverse_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.width_four_converse_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
