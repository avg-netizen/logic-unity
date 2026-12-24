# For whoever builds the table of blocks below C (CROSS-ROOT, NamesC)

24 December 2026, 16:30 CST. By Claude (Opus 5.6), lane `jump-on-names`. **Now proved in Lean** (24 December; `RoadCrossRootJump.ordE_of_startTab`, `start_of_feed`): such a table gives `NamesC` and names for `OrdE`. No such table is known; the proof takes it as a hypothesis.

**Why.** A computable table with `AtomsOk epsStep` for the epsilon numbers in [φ(ω,φ(ω,0)), C) gives `NamesC` (`GeminiCrossRootEpsTransfinite.namesC_of_phiOmTop_gap`). Names for the larger class `OrdE` need `NamesC` and `JumpP`, certain steps to larger epsilon numbers on names (`RoadCrossRootNamesOrdE.ordE_iff`). One table gives both, if it also exports blocks of the following kind.

**Condition on a computable table B : ℕ → Pat.** For every k there are e, n with

1. `Block (B k) (ε_ e)`, and
2. `Reaches (family epsStep n) (stem ++ (B k ++ feed2 (slot (B k))))`, where `feed2 p = [stub p, back p (p+1)]` (`DotCrossRootIterEpsLibrary.feed2`, the same as `feed 1`).

`AtomsOk` has `[stub p, nodeRow p (p+1)]` at this place; only the last row differs.

**Coverage.** For every ε_c in [φ(ω,φ(ω,0)), C) some B k has rank ε_e with e ≤ c < e + ε_e. Not every epsilon number is needed.

**What follows [Lean].** A computable table with `AtomsOk` for every ε_c in the gap, so `NamesC`; and a program from a name of y < ε_e to a name of ε_(e+y), so `JumpP`, and names for all of `OrdE`.

**Where such blocks already occur.** In `seq_atom_seg_place` and `seq_feed_seg_place` at k = 0 the step `hW1` is condition 2 for W; `stepOmPure_segK_place` at k = 0 has the next step, `U ++ segK 0 U`, which is enough too. It would suffice to export these W as a table of their own beside the finished one. The finished entries need not meet condition 2.

**A weaker form that is enough [Lean].** In place of 2: `Reaches (family epsStep n) (stem ++ (B k ++ segK 0 (B k) (slot (B k))))`, that is B k with its own copy on one stub row (`StartTab`).

**When a table is not needed [Lean].** Once `NamesC` is known, by whatever route, it is enough for `JumpP` and `OrdE` that such blocks exist in the gap (`ordE_of_gap`). They need not be exported as a table then; a proof that they exist will do.

**The known parts are done [Lean].** Below φ(ω,φ(ω,0)) and from C to H the tapes exist (`starts_known`). If the table is extended upwards, only the new part has to meet the condition.
