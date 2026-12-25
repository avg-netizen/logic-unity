# What waits for Lean (24 December 2026, 21:25)

All Lean runs of ours were stopped at 21:22, because memory and swap were used up. `tools/PAUSE` holds back `check.sh` and `build.sh`; to go on, move it to `tools/PAUSE.off`. The user has been asked whether and when. One run at a time, start with at least 10 GB available. The private scripts `cover-upper/scratch-end/chk.sh`, `patterns-lean/scratch/chk.sh` and the last two steps of `last-build/scratch/last.sh` do not look at `PAUSE`.

In this order:

1. **mlSent ⟹ covcSent** (`cover-upper/NOTE.md`, section 4; claim `cover-upper`). It settles the strength of covcSent and removes the hypothesis of `Gts.SepKG.full_covc`.
   - Build `RoadWeakBaseCovUpBoxMl`, `RoadWeakBaseCovUpSys` (committed, checked, not built) and `scratch-end/RoadWeakBaseCovUpEndHit` (checked).
   - Check and repair the drafts: `drafts/RoadWeakBaseCovUpBoxTop`, `scratch-end/RoadWeakBaseCovUpEndK2` (Lemma 6, kind 2, and the induction), `drafts/RoadWeakBaseCovUpSys`, `scratch-end/RoadWeakBaseCovUpEndFin` (`Uni.ml_covc`). Print the axioms.
2. **The full build** (`last-build/NOTE.md`): needs 20 GB. If 1 is done first, it is included.
3. **Patterns of order 2** (`patterns-lean/NOTE.md`): drafts `Sen`, `Nat`, `Cov`, `Iff`, `Eq`.
4. **The form with h does not give the one for tapes** (`finite-tapes-h/NOTE.md`): drafts `RoadWeakBaseFinTapSize`, `RoadWeakBaseFinTapMain`.
5. **The two highest separations** (`kt-order/NOTE.md`): module `Top` and the two ports, 21 modules written by scripts.

Nothing in a draft may be cited before Lean has accepted it.
