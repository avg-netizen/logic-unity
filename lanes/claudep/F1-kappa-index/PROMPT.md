# F1: the κ-index law for pure order two (Lean)

Read `lanes/claudep/RULES.md` first and follow it. You are a fresh session paid from a small API balance: read only what you need, do not survey, stop at the halting condition. Write Lean only in NEW files `lean/LogicUnity/CrossRepo/RnKappaIndex*.lean`; write your report to `lanes/claudep/F1-kappa-index/REPORT.md`. Edit no existing file. Build only your own modules (`lake build LogicUnity.CrossRepo.RnKappaIndex...`, run from `lean/`, under `timeout`).

## Statement (paper argument by a steering consult, `lanes/claudep/S1-steering/REPORT.md` §0 — read §0 only)
For rows of a presentation `presents (· ≤ 2) false rows` (OriginalProblems.Patterns), write ≤₁ for `rows 1`. Call κ ≤₁-minimal if no u < κ has `rows 1 u κ`; lh(κ) = the greatest y with `rows 1 κ y` when it exists.
(a) `HardWall rows H` (defined in `RnSerialCalibrationShift.lean`) ⟺ H = lh(κ) for some ≤₁-minimal κ with bounded reach.
(b) κ ↦ lh(κ) is strictly increasing on ≤₁-minimal κ; hence the position of a hard wall among hard walls equals the order type of the ≤₁-minimal ordinals below its root ("value index = κ-index").
(c) A strict limit H* of hard walls is ≤₁-minimal and the least hard wall above it is lh(H*).
(d) Connect to the repo's value index: `RnCanonicalValueLimit.valueIndex` (Astra) — attained order-two values are exactly hard walls below `Alexander313.Carlson.coreBound` (`RnUnmarkedCore313.mem_unmarkedMaxima_iff_carlsonHardWall`, `mem_unmarkedMaxima_iff_wilkenHardWall`) — so state and prove: valueIndex v = order type of {κ < root(v) | κ ≤₁-minimal} (restricted below coreBound as needed); then the restatement of `RnEncoderUnitForest.hasValueU_iff` as "the root of v is the (U.t x)-th ≤₁-minimal ordinal".
The argument uses only: transitivity of row one, the interval property (a ≤₁ c, a ≤ b ≤ c ⇒ a ≤₁ b), reflexivity, and existence of a greatest reach (lh) where needed. Find these in the repo (e.g. `rowOne_between`, `RnExactHorizon.Row1Laws`, `RnHardWall`, `RnAnFamilyLaws`, `Proofs.N61`); if one is not available from `presents`, say exactly which and stop.

## Files to read (only these, unless a specific lemma is missing)
`lean/LogicUnity/CrossRepo/RnSerialCalibrationShift.lean` (HardWall), `RnHardWall.lean`, `RnHardWallSigma.lean`, `RnExactHorizon.lean`, `RnUnmarkedCore313.lean`, `RnCanonicalValueLimit.lean`, `RnEncoderCore.lean`, `RnEncoderUnitForest.lean` (statements only).

## Halting
Stop when (a)–(c) compile (and (d) if reachable), or at the first unavailable property. Integrity: no `sorry`, no `native_decide`, `#print axioms` standard only; put `#print axioms` lines for each main theorem at the end of the file. REPORT.md: exact statements, build status, axioms, what failed, single next step. Final message: five-line summary.
