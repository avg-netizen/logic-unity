1. **Both groups are small, ported and built.** Each cone is 7 Unity modules beyond `IV6/` (3 shared, 11 new in total; exact traversal on the ported copies). `lake build Proofs.Dec12.IV6Core` and `lake build Proofs.Dec12.II6Segment` succeed (1358 jobs each), and all 10 restated theorems show only `propext`, `Classical.choice`, `Quot.sound`.
2. **Deviation that needs your decision:** `II6/OrdinarySpectrum.lean`, `LimitExtension.lean` and `FiniteLevelExtension.lean` are declaration subsets, not whole-file copies. Whole copies would need about 183 Unity modules (source-level estimate, not Lean-checked). Only `first_source_iff_finite_levels` depends on them; the other eight theorems use full copies only.
3. **Layout and additions:**
   - The shared modules `LevelCore`, `HigherSourceTransfer` and `FirstAdditivePair` live in `IV6Core/` only, and `II6/` imports them.
   - `II6Segment.lean` has one unrequested extra, `ii6_signed_core_below_intersection_omega` (the first theorem with `firstIncomingLimit` rewritten to the `enumOrd … ω` form).
   - Two import lines were added to fix the only build failures: `Mathlib.Tactic.IntervalCases` and one `Proofs.Dec8` module.
4. **Notes to change (not edited):**
   - The IV-6 note becomes "Lean, in this repository" throughout.
   - The II-6 note becomes "Lean, in this repository, partial", and its claim that `FirstStrictPair` is a Unity definition is wrong (it is in `Proofs/N61/PureThirdSourceInterval.lean`).
   - The duplicate-declaration hazard with Unity now covers 14 modules.
   - Sources are identical at the pin `37eb2281587e` and the copy commit `5ed3adab2496`.
5. **Next step:** accept or reject the three subset files. If rejected, drop `II6/` and the last theorem of `II6Segment.lean`, and record `first_source_iff_finite_levels` as "Lean, external". Full details are in `lanes/claudep/L2-cones/REPORT.md`.
