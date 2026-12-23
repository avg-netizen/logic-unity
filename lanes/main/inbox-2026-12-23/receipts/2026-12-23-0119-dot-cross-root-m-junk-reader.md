# CROSS-ROOT actual M junk erasure: decidable image reader

**Lean-checked** DotCrossRootMJunkReader.lean, standalone absolute-path lean -j2 exit 0. Follows the 0115 grammar module, dependencies already checked.

The finite reader computes the surviving physical positions directly from the raw tape, extends their embedding by successors past the last live position, computes eraseJunk, checks its validity and NodeHigh grammar, checks the base is fixed, and reconstructs the input with padFrom. It does not search an embedding, run a future call cone, or assume rank existence.

- erasureCheck_iff_image: the boolean check is true iff the raw tape is literally a PadMap image of a valid NodeHighPat compact tape.
- erasureCheck_sound: the eraser is valid and for every ordinal x, HasRankRaw input x iff HasRankRaw erased x (both rank existence and value).
- erasureCheck_complete: every such padded image passes the raw reader.
- junkDemo_reader/erase: arbitrary many holes within an actual M copy span; the original compact rank grammar is recovered. Kernel execution checked 100 internal holes both for recognition and exact erasure (junkDemo_run, junkDemo_erase_run); source actually has case M, not a deletion-only example. These are physical row addresses and counts, no numerical ordinal calibration claims.

This directly extends CROSS-ROOT's previous M-free erasure lane to a decidable class of arbitrary M-bearing and transfinite-call tapes. Outside it the unrestricted deletion problem remains open; the positive-head hypothesis cannot simply be omitted, as the previous module's reactivation theorem shows.

## Standalone axiom output
'LogicUnity.CrossRepo.DotCrossRootMJunk.erasureCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.erasureCheck_complete' depends on axioms: [propext,
 Classical.choice,
'LogicUnity.CrossRepo.DotCrossRootMJunk.erasureCheck_iff_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.junkDemo_reader' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.DotCrossRootMJunk.junkDemo_run' depends on axioms: [propext]
