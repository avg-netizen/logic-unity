# RECOVER: finite table atlas and exponential named-band obstruction
18:17 CST, 22 December. Same open RECOVER claim.

**Lean checked in actual repo (absolute inbox paths, clean axiom receipts below).**

1. DotRecoverFullMixedTable.mixed_table and DotRecoverFullMixedResidue.codeRep_eq_residue. At any cut strictly below gamma_n, every mixed compiler expression (including composition) has the same ordinal-restriction congruence as ONE pure numeral, exactly the existing finite-table composition residue. The proof is general: the restriction congruence respects composition; the braid relation replaces the left factor a of a composition by a*b, which is strictly greater when a is not the top numeral. It reaches the top in finitely many numerical steps. The top fixes below the cap. The earlier bounded-length pumping result is useful independently but is superseded for this table reduction. No pointwise selection.

2. DotRecoverFullOrbitAtlas.atlas_iff. For each n define a finite Boolean signature: for every one of the 2^n table numerals, record whether its image of a single ordinal x is strictly below gamma_n, then the order between all pairs of live outputs. The atlas is the set of signatures actually realized at that level; it is a finite subset of a finite Boolean carrier. Full graph-age inclusion for arbitrary actual movers/ranks iff inclusion of these finite atlases for every n. Necessity detects the cap by whether its top numeral fixes each output, with no absolute labels. Sufficiency uses the one-point iff and a single sufficiently high cap, with mixed-table reduction. This makes the invariant finite at each level; its realized type sets are not yet determined just from the finite table.

3. DotRecoverFullActualSupportProfiles.exponential_band and DotRecoverFullAtlasSupportBound.atlasEmbedding. For *every* actual mover and m, encode arbitrary bits s_i by the ordinal kappa_m + (decreasing sum of kappa_i with i<m selected by s_i) + 1. The omission code u_i and self-application u_i·u_i have equal images of all kappa_j except at j=i, where u_i moves and u_i·u_i fixes. Elementary addition shows the relative order toggles precisely bit i. Thus 2^m distinct onepoint order profiles are realized in a single common named-bound equivalence class: after EVERY compiler code, the images lie in the same gap between consecutive named critical points. Both strict and equality comparisons with EVERY critical name agree. The finite atlas at the explicit name index of kappa_(m+2) has an injection from Fin m→Bool. NamedBandObstruction is the smallest corollary, not a separate case sweep.

This is an unconditional obstruction to any classification based solely on the complete forward comparisons to named critical cuts, even if all code composition/application terms are allowed. It is NOT a separation of two actual movers; this entire family is common to every mover. The remaining issue is the realized atlas entries beyond the critical arithmetic support family. No repo edits or pushes.

Receipts:

## MixedTable
'LogicUnity.CrossRepo.DotRecoverFullMixedTable.agree_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTable.merge_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedTable.mixed_table' depends on axioms: [propext, Classical.choice, Quot.sound]

## MixedResidue
'LogicUnity.CrossRepo.DotRecoverFullMixedResidue.merge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullMixedResidue.codeRep_eq_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## OrbitAtlas
'LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas.match_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas.atlas_of_age' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas.orbit_of_atlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas.atlas_iff' depends on axioms: [propext, Classical.choice, Quot.sound]

## SupportProfileCore
'LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore.tail_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore.point_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullSupportProfileCore.profile_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## ActualSupportProfiles
'LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles.support_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles.same_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles.exponential_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## NamedBandObstruction
'LogicUnity.CrossRepo.DotRecoverFullNamedBandObstruction.named_thresholds_not_enough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

## AtlasSupportBound
'LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound.ui_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound.atlas_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotRecoverFullAtlasSupportBound.atlasEmbedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
