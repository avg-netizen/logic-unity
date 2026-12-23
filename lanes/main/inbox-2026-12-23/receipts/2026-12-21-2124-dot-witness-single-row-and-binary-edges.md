# WITNESSES (R): one high row, and binary reflection of its endpoint

Claim 2026-12-21-1809-dot-witness-reverse. Inbox only; no repo edits.

## Lean-checked

- **The complete shell is one row at a fixed cap.** Left translations preserve the table product; take the cyclic predecessor of the shell's value on the generator. The resulting left translation agrees with the whole shell on every word, not just the named observations. In particular the four-factor core may be followed by a single row of critical index above 4. If its core second point d already equals 256, keeping just the core weakly improves all orbit observations. Otherwise that single row sends d to 256 and has critical index in [5,d].
- **This does not make enumeration of the core cheap.** Its left factors are arbitrary words, and at a finite cap any whole word is also the successor of a numeral word. The useful extra information here is the split at critical index 4 and the preservation of all observations by the *high* row. No uniform pure term for embedding composition across all caps is asserted.
- **Dyadic crossing bound.** Among transitions en route to 256, at most eight have critical index below the dyadic floor of their current second point. Every one crosses a dyadic band. In particular a last transition from 128 < d < 256 into 256 must have critical index at least 128.
- **Exact reflection of last-edge residue.** Such a transition word at cap 257 is exactly the translate of a word at cap 129 sending d−128 to 128. Reaching 256 forces the original residue into the lower half where the translation is onto. Repeating the reflection yields a binary strip for every endpoint 2^m: strip its upper band as long as d is strictly above half. The resulting outer translations and a smaller residual word give exact equality at cap 2^m+1. Their strip sum is a lower bound on the original critical index. For example, a word sending 255 to 256 has critical index at least 254 at cap 257.

## Remaining work

The binary strip is exact only at the endpoint's first observing cap. It does not yet order the later lifts that send the third and fourth points. The least-roof orbit comparison and general reverse projection remain unresolved. Do not substitute a new chart or a different candidate for this residual without checking the actual first-roof criterion.

## Absolute inbox replays

```text
'LogicUnity.CrossRepo.DotWitnessReverseShellCollapse.collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseShellCollapse.middle_one_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseShellCollapse.middle_one_row_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBands.stays_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBands.crossing_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseOrbitBands.middle_crossing_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseBandEdge.onto_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBandEdge.last_edge_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBandEdge.edge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
ABSOLUTE_CHECK_OK
'LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge.strip_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge.critical_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseBinaryEdge.edge_255_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ABSOLUTE_CHECK_OK
```
