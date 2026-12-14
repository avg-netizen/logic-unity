# December 14 central audit replay

- Unity baseline for the original audit: `4aa0fe107b0d7504e1c1c355e66254d76ee2e182`.
- Compatible Lineages source revision for the imported dependency:
  `e407174128c3402a5e756de92daca94259c95631`.
- Lean `4.32.0-rc1` (commit `b4812ae53eea93439ad5dce5c26591c31cb697`),
  mathlib `360da6fa66c1273b76b6b2d8c5666fd5ac2e3b56`.
- Recompiled the closure with Lean, in import order: 770 imported project
  modules plus the audit driver. This verifies the selected closure
  in cloud scratch, not a default whole-repository build or a run on
  the local agent's checkout. No Lineages changes were made.
- The 259 `#print axioms` checks completed with only `propext`,
  `Classical.choice`, and `Quot.sound`. Output was byte-for-byte equal
  to [the previously committed result](i1-dec14-reflection-handoff.axioms.txt)
  (35,057 bytes).
- SHA-256, audit driver:
  `43d06a194e1330cdbf61d66cdb28b3ad8e85fb18e4b540e6d308507d3d4fc10e`.
- SHA-256, verified replay:
  `2ffbf48f3fb49499d5e03736686af433466d55ec6db4b2e0634d768a20eb4784`.

To repeat with the normal project Lake environment, build the imported
closure, then run `lake env lean verification/i1/Dec14ReflectionHandoffAudit.lean`
from `lean/`. The afternoon driver
`verification/i1/Dec14AfternoonAudit.lean` separately covers the new
formalization, with results in [the afternoon audit](i1-dec14-afternoon.axioms.txt).
Neither driver is a machine check of the hand-written forcing,
constructible fine structure, or ultrapower arguments.
