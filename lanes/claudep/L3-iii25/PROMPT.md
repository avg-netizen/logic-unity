Read `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/RULES.md` first and follow it.

# Task: finish removing the freeness-supplier premise in Lineages, and register the December 12 modules

You are in `projects/inverse/logic-lineages`, branch `work/unity-transfers-20261212`. `Proofs.III25.DJFreenessSupplier` is now a theorem here: `Proofs.III25.dj_freeness_supplier` in `lean/Proofs/Dec12/DJSupplier.lean`, which already restates seven dependants without the premise. Read that file and `notes/original-problems-2026-12-12/III25-DJ-SUPPLIER.md`.

1. Find every remaining theorem in `lean/Proofs/` that still takes `DJFreenessSupplier` as a hypothesis (Grep; known ones are in `Proofs/Dec6/GuardedQuarterTopTrap.lean`, `GuardedQuarterOneCell.lean`, `GuardedQuarterTrapBoundary.lean`). For each, add a premise-free restatement in a new file `lean/Proofs/Dec12/DJSupplierDec6.lean` (same style as `DJSupplier.lean`: one-line proofs applying the old theorem to `dj_freeness_supplier`; keep `SourceUnbounded` as a hypothesis where it was one). Build with `cd lean && lake build Proofs.Dec12.DJSupplierDec6`, with `#print axioms` for each.
2. Read `lean/README.md` only as far as needed to see how proof modules are registered or listed there, and write, in your REPORT, the exact text to add for the modules under `lean/Proofs/Dec12/` (`Seed/`, `DJSupplier`, `IV6/`, `IV6Closure`, `IV6Core/`, `IV6Core`, `II6/`, `II6Segment`, and your new file). Do not edit `lean/README.md` or any note.
3. Say in one paragraph whether, with the supplier proved, any statement in `notes/original-problems-2026-12-08/III25-Q10-EXACT-FOOTPRINT.md` or `notes/original-problems-2026-12-10/III25-GUARD-SCALES.md` is now stronger than written (quote the sentence and give the new form). Read only those two notes.

Stop rule: stop after the build and the report. You may write only `lean/Proofs/Dec12/DJSupplierDec6.lean` and `/home/other/storage/projects/palace2/projects/logic-unity/lanes/claudep/L3-iii25/` (REPORT.md there).
