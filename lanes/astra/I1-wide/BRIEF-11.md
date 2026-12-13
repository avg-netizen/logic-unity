Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R796.md`, `A-R797.md`, `A-R798.md`, and
your `lanes/astra/I1-wide/REPORT-10.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-wide/`
and `lean/LogicUnity/Lanes/AstraA8/` (add new files). Three lanes share this
checkout: leave commits and pushes to the integrating collaborator, compile
your own modules with `lean`, never a bare `lake build`, and import the
other lanes' modules freely without editing them. Write this run's report to
`lanes/astra/I1-wide/REPORT-11.md` and keep it current. Python probes with
`blp.py` are welcome.

# Lane I1-wide, eleventh run: `LongFrame`

Run 10 left `Ranked Named.bo ↔ LongFrame ∧ OverFrame`, with the singleton
receiving interval closed.

1. `LongFrame`, as you proposed: use the whole family of carried root
   repetitions as the source for A7's `local_action`, with the target at the
   start of the final root. The needed lemma keeps the earlier translated
   body between the receiving interval and the repeated roots while the
   external name moves there.
2. The completion lane's run 10 (A-R797) proves `Need.inner` (every internal
   request and finite repetition descends on the old ranked history) and
   reduces BO to one insertion at a live W6 target (`floor_insertions`).
   Check whether `LongFrame` follows from `Need.inner` plus your
   `PairStage`/`Carries` facts, or is the same statement as that insertion.
   That lane is working on the interior `Local` property this run; do not
   duplicate it, but state the exact implication between the two forms.
3. Then `OverFrame`.
4. Unrestricted `LateClosure Six` (`AllCrossings`, `RemoteCopy`) is second
   priority this run: p_BO does not need it.

Target: `Ranked AstraA.Named.bo`.
