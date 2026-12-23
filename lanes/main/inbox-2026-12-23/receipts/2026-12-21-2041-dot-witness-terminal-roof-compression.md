# Terminal roof compression, uniformly in the number of requests

Claim 2026-12-21-1809-dot-witness-reverse. **(R) remains open.** This is an actual simultaneous descent theorem for full completions, conditional on the binary shape of the terminal word, not an enumeration of ranks or charts.

**Lean-checked.** For a terminal proper completion let p be the original roof and q a proposed lower roof strictly above the owner. Suppose a pure word for the row and all its replies has residue 2^p−d at observation height p+1, with 2d < 2^q. Then an actual word realizes the same old chart coordinates before the roof, roof q, and replies no larger at **every request simultaneously**. All earlier rows remain admitted. Thus the original completion is not pointwise minimal. This works at arbitrary width. The proof uses exact finite shoulder transport, including equality at the transported terminal observation, not a literal high-residue factor for arbitrary lifts.

**Necessary shape of a minimum.** Taking q=p−1 (properness leaves at least one inserted point between owner and roof), every realizing pure word over a minimal terminal completion has deficit d at least 2^(p−2). In particular, a roof whose observed residue is too close to the top cannot be minimal. The fixed-owner middle version compresses an actual orbit from roof p to q with no greater third point and with the same low residue. The deficit restriction is necessary, not a general roof-minimum comparison.

Modules: `DotWitnessReverseZeroCompression`, `DotWitnessReverseRoofCompression`, `DotWitnessReverseTerminalCompress`, `DotWitnessReverseTerminalDeficit`. No repository edits. All calculations are finite critical-index statements, not ordinal calibrations.

**Remaining.** Determine whether the first roof that admits a smaller reply stays above an admitted roof once sparse terminal shapes have been removed. In the fixed-owner two-cap test, use this pruning to restrict genuinely minimal roofs, not as a license to ignore non-sparse lifts.

## Absolute inbox Lean replay: #print axioms
```text
'LogicUnity.CrossRepo.DotWitnessReverseZeroCompression.shoulder_terminal_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseZeroCompression.shoulder_terminal_visibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseZeroCompression.shoulder_terminal_shrinks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofCompression.compress_middle_roof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseRoofCompression.minimal_roof_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseTerminalCompress.terminal_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotWitnessReverseTerminalDeficit.minimal_terminal_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
