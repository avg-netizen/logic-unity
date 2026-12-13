Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R792.md` and your
`lanes/astra/I1-wide/REPORT-8.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-wide/`
and `lean/LogicUnity/Lanes/AstraA8/` (add new files; do not rewrite filed
ones). Write this run's report to `lanes/astra/I1-wide/REPORT-9.md` and
keep it current as you go.

Do not commit or push. Compile your own new modules; do not run the
shared gate.

# Lane I1-wide, ninth run: the Stationary test

Run 8 ended at
`separated_iff : LateClosure Six ↔ WellFounded Stationary ∧ (∀ i, WellFounded (MovingName i)) ∧ WellFounded Remote`,
with `relative_cuts_iff` placing all three inside one transient pattern over
a ranked strict prefix.

1. **Stationary.** Your stated next step: a comparison for direct last-row
   failures under `Stationary.insert`, tracking the first position at which
   the later ranked K differs from the earlier output and using the boundary
   budget there, including the case where that position has become protected
   inside a longer K. Prove `WellFounded Stationary`, or give the literal
   pattern where the comparison fails.
2. If Stationary closes, take `MovingName i` next: `MovingName.supplier`
   says a changed source/head pair must use i as source. State what the
   descent would be.
3. `Remote` only if both close.

Target: `LateClosure Six`. After each closed test restate the equivalence
with the remaining ones. No bounded search beyond testing a definition.
