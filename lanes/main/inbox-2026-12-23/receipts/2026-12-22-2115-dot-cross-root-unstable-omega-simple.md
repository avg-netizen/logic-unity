# CROSS-ROOT: direct rank/comparison law for all isolated omega bodies

**Lean-checked, absolute inbox check exit 0:** `DotCrossRootUnstableOmegaSimple.lean`. Active claim 2058, no repo modifications.

The two Gain channels in the prior result are **mutually exclusive**. If an old-prefix return exists, every original prefix is entirely non-M: a non-M deletion or successor removes only the last row, and an E step retains the old dropLast as prefix of every child. A limit old-return gain has at least one child with old return. Thus by induction all original prefixes have case ≠ M. Conversely the verified decidable Clear criterion excludes any M along the entire cone. This yields an ordinary raw arithmetic formula with no intermediate gain extractor:
   
- if `noMOK (base ++ D)` accepts, r(omegaPointer D)=r(D)·ω;
- otherwise r(omegaPointer D)=max(r(canonical D)·ω,r(D)).

`omega_simple_ranked_iff`: rank existence iff body ranked, and canonical body ranked in the second case. `omega_not_clear_parts`: both component ranks exist below or at the parent rank whenever the parent is ranked. `product_formula_iff`: for positive body rank, the old stable formula agrees in the non-Clear case iff the two leading omega multiples agree. The claim is uniform over any nonempty valid isolated body; no stability assumption, row width bound or enumeration of ranks.

This gives an immediately implementable cross-root clause using the existing body translator recursively and only in the non-Clear case also translating the canonical body. The exact arithmetic uses existing multiplication-by-omega and name comparison. Implementation is underway; this does not cover non-isolated omega-pointer bodies.

## Axioms
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.Gain.raw_present_clear' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.Gain.exclusive' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.omega_clear_rank' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.omega_not_clear_rank' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.omega_not_clear_parts' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.omega_simple_ranked_iff' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple.product_formula_iff' depends on axioms: [propext,
