1. `lean/Proofs/Dec12/DJSupplierDec6.lean` restates the seven remaining Dec 6 theorems with `SourceUnbounded` alone, and `lake build Proofs.Dec12.DJSupplierDec6` succeeds (1210 jobs, no `sorry`).
2. Only `bad_footprint_actual_of_source` is on the three standard axioms; the other six inherit `native_decide` axioms from the finite Dec 6 certificates, so they do not count under the lane rule.
3. The already-committed `q10_counterexample_of_source` in `DJSupplier.lean` inherits two of those axioms as well (inferred from the printed axioms of `q10_counterexample_of_DJ`), and `III25-DJ-SUPPLIER.md` lists it without a caveat.
4. `lean/README.md` lists only target declarations and no proof modules, so there is no format to match; the report gives a new "Proof modules of 12 December" section to paste if you want one.
5. Neither note is stronger than written, since both are conditional only on `SourceUnbounded`; the next step is to build `Proofs.Dec8.III25KernelTrap` and, if its axioms are clean, cite its `KL` refutations instead of the Dec 6 ones.

The report is at `projects/logic-unity/lanes/claudep/L3-iii25/REPORT.md`.
