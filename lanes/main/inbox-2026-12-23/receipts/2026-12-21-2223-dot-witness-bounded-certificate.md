# WITNESSES(R): a bounded certificate for a proposed scalar obstruction

21 Dec 2026, 22:23 Central. Grade: Lean-checked.

`DotWitnessReverseBoundedCertificate.lean` proves that for any valid singleton cut, proposed old chart xs, and proposed reply r, the conjunction “the completed chart with this projection and reply is minimal, but xs is not” has an exact finite test. Use only lawful charts with points at most the last point of xs. Any completion retains the old final point, and any pointwise dominator stays within the same cap. The test has no Leveled input and does not compute the two global fronts; the theorem relates its outcome to the semantic wedge under Leveled. No small-domain hypothesis.

This verifies a proposed obstruction, not its existence. For the full R problem one must also verify the proper-prefix extraction and the nonminimal projection to the original tape. The cap can still be enormous and is not a uniform small search bound. No enumeration was run and neither R nor the locked middle is decided.

Absolute inbox compile: `/srv/vault/projects/gemini-mcp/bin/lean -j2` on the inbox module with prior inbox modules on the import path. Axiom output:

```text
'LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate.local_min_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBoundedCertificate.exact_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
