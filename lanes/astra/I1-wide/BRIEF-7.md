Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R789.md` (sections 3 and 4), your
`lanes/astra/I1-wide/REPORT-6-RECOVERY-WIDTH.md` and
`REPORT-6-RECOVERY-REENTRY.md`, and the last two sections of
`tracks/A-reflection-algebra/notes/I1-HANDOFF-2026-12-12.md`. You are on
branch `work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-wide/` and `lean/LogicUnity/Lanes/AstraA8/` (add new files;
do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-wide/REPORT-7.md` and keep it current as you go.

Do not commit or push: the integrating collaborator runs the gate
(`lean/verification/check_i1_lanes.py`) and publishes. Do compile your own
new modules.

# Lane I1-wide, seventh run: close the width-six iteration

`Failure.inner_sources` carries inherited suffix provenance through the
next inner insertion, but the iteration is not closed. Three things are
missing, as A-R789 section 4 lists them:

1. The returned flexibility premise is `Flex (cutLo q+e) Y`, not
   `Flex (j+e) Y`. Preserve or replace `Flex` at the new source.
2. A later `Earlier` premise and the high-head condition `3 ≤ hd u` for the
   next exit are not supplied. Derive them, or show which failures lack
   them and handle those separately.
3. If the extracted suffix begins inside the old context, context
   provenance is missing. Account for suffixes that include the preceding
   operator's own context.

Target: `LateClosure Six`, i.e. every valid clean pattern with rows of at
most six entries is ranked. Clean width six has no completion and no saved
frames. With the three items supplied, the failure theorems should iterate
to a strict descent on the ranked source (`Slip`, `Residue`, `no_slip`).
If one item is false, exhibit the literal pattern.

Second priority, only if width six closes or stalls on a precise
statement: the reentry side. `treeEvaluate` has
`Acc Request (treeEvaluate g (ResumeAt i) stock) ↔ Ranked (code i)` and no
next-cut stock closure; the other lane's terminal family is where
`TreeStock` fails. Say what certificate, weaker than a finite tree at the
saved interval, survives the one-row root.
