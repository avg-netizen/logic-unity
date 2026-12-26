# Exact computable universal tape family for the certificate converse
**Lean-checked.** DotWidthFourDisplayUniversalTape.lean. Depends on the prior four modules in memo 2118. This is a further global reduction, not a bounded tape test.
For any width n≥4 and any N the executable function universalTape n N first pads a base to supply N old addresses and enumerates all legal demands using sublists of lengths at most n−2, the two bounded last pins, and bounded strides. It appends the four-row plain relay gadget to each request. No noncomputable choice or ordinal representation is used in this tape program. The proof shows every resulting tape is Valid and its width is at most n; every certificate for it simultaneously supplies all legal facts on the first N points. Consequently UniversalCert n ↔ HasCert n, with UniversalCert n requiring certificates only for the one computably described family of tapes. This family also gives HasLong n. In width four every universalTape 4 N is unconditionally ranked by the existing theorem; the exact outstanding statement is that they have system certificates (four_converse_iff_universal). The gaps concern actual finite reflection maps, not additional rank calculations.
I did not derive existence of a certificate from the thin rank proof: its descent controls literal calls, not arbitrary finite tests or facts arising in another chart. Nor does the construction alone produce the long step-one fact in HasWeak 4. Width-four auxiliary rows suffice to transfer arbitrary *legal* facts, not arbitrary nonlegal shift chains.
Lean exit 0. Exact axiom output:

```
'LogicUnity.CrossRepo.DotWidthFourDisplay.mem_requests' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.universalTape_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.cert_of_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.universal_iff_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.universal_four_ranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWidthFourDisplay.four_converse_iff_universal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
