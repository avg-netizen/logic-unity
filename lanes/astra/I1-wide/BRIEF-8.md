Read `lanes/astra/I1-common.md` first (all sections, including the update
of 2026-12-13), then `tracks/A-reflection-algebra/notes/A-R790.md`,
`lean/LogicUnity/CrossRepo/RawRelativeClosure.lean` (statements only), and
your `lanes/astra/I1-wide/REPORT-7.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-wide/`
and `lean/LogicUnity/Lanes/AstraA8/` (add new files; do not rewrite filed
ones). Write this run's report to `lanes/astra/I1-wide/REPORT-8.md` and
keep it current as you go.

Do not commit or push. Compile your own new modules; do not run the
shared gate.

# Lane I1-wide, eighth run: the two cut tests

Run 7 ended at
`alternatives_iff : LateClosure Six ↔ WellFounded FixedCut ∧ WellFounded FreshCut`.

1. **FixedCut.** Your stated next step: a restriction lemma for FixedCut
   paths that tracks the images of the external suppliers of the first
   argument through later tests, projects a repeated supplier back to a
   strict test below the first ranked input, and separates exits first
   introduced by the growing argument. The missing comparison is agreement
   of the two renamings on those suppliers. Prove it, or exhibit the
   literal FixedCut pair where the renamings disagree.
2. **FreshCut.** Each tested interval begins beyond the whole previous
   context. `RawRelativeClosure.relative_ranked` / `ranked_of_under`
   (A-R790) may help here: inside a call- and prefix-closed class it is
   enough to rank a transient X with `Ranked X.dropLast`, so a context
   that is a proper prefix of the pattern at hand is ranked together with
   all its descendants, and the class may carry an invariant of your
   choosing (clean, width six, and whatever `Checked` needs). State
   whether FreshCut becomes vacuous, or reduces to FixedCut, when all
   contexts are proper prefixes of one transient pattern in such a class.
   If neither, say what remains.

Target: `LateClosure Six`. If one half closes, give the equivalence of
`LateClosure Six` with the other half alone. No bounded search beyond
testing a definition.
