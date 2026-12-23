# CROSS-ROOT: exact ordinal law for unstable isolated omega-pointers

**Lean-checked, standalone exit 0.** `DotCrossRootUnstableOmegaRepeat.lean`, following `DotCrossRootUnstableOmegaMoves.lean`. No repo edits.

For any nonempty valid isolated body D, let a and b be the optional two-channel gains of its actual raw tree (old-prefix return and first-M return, respectively). Let c be the rank of the canonical completion of the body, needed only if b is present.

1. `omega_ranked_iff`: the native omega pointer over D is ranked iff the actual body has the two-channel Gain and its canonical completion is ranked whenever b is present. This is necessity as well as sufficiency. No stable-prefix hypothesis. In particular, existing rank of the repeated body implies a ranked standalone body and also a ranked completion if it uses M. The latter follows by lifting a first-M path over a second copy and reaching the completed first copy.
2. `omega_both`: if both gains are present, the exact rank is max(c·ω, b+a·ω).
3. `omega_complete_only`: if only first-M return is present, exact rank max(c·ω,b).
4. `omega_raw_only`: if only old-prefix return is present, exact rank a·ω.

Proof: canonical composition factors all copies. The rank of n+1 copies is max(r_n+a, c·n+b), with absent contributions omitted. Compute the actual dyadic supremum (not an arbitrary chosen E child), using strict monotonicity and the exact ordinal shift supremum sup_n(c·n+d)=max(c·ω,d). The arithmetic proof uses the leading monomial of c and handles c=0. Gain itself always exists on ranked isolated bodies as previous module proves.

The ordinary stable formula rank(D)·ω is not assumed for the unstable case. We have a complete exact formula in terms of the two gains, not yet a raw compiler extracting those gains on every input. Next attack: determine which channel is actually present and build a falsifier to the ordinary product law if one occurs, or prove sufficient new constraints on the gains to recover the simplest formula.

## Axioms
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.canonical_rep_rank' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.rep_rank' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.omega_gain_rank' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.omega_ranked_iff' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.omega_both' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.omega_complete_only' depends on axioms: [propext,
'LogicUnity.CrossRepo.DotCrossRootUnstableOmegaRepeat.omega_raw_only' depends on axioms: [propext,
