Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R800.md` to `A-R803.md`, and your
`lanes/astra/I1-floor/REPORT-3.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-floor/`
and `lean/LogicUnity/Lanes/AstraA9/` (add new files). Three lanes share this
checkout: leave commits and pushes to the integrating collaborator, compile
your own modules with `lean`, never a bare `lake build`, and import the
other lanes' modules freely without editing them. Write this run's report to
`lanes/astra/I1-floor/REPORT-4.md` and keep it current. Python probes with
`blp.py` are welcome.

# Lane I1-floor, fourth run: the grammar of the two-pair tape

p_BO is ranked. The next literal target is the two-pair start tape,
`Ranked (Stages.startTape 2)` (`two_remainder`, `two_frontier` in A7 are
its exact forms; `frontier_bo` has no converse, so it is not a corollary).
The completion lane is attacking its rank directly this run. Your lane does
for it what run 1 did for the floor.

1. **Grammar.** A bounded map (A-R801) finds below the two-pair tape the
   floor's shapes plus eight-entry rows of step 4 and one nine-entry row of
   step 4, transient rows moving one or two names (once three), and
   completions inserting at most one row. Find the inductive invariant
   (the analogue of `Book`/`G`, with what a face points at and how it nests)
   and prove `∀ X, Under (Stages.startTape 2) X → G₂ X`, with a width bound.
   Test candidates in Python first (`lanes/astra/I1-floor/check.py`).
2. **Exact M children** for the new shapes, including the completion that
   produces a face and what a face copies (A7's run-9 `restart_call`,
   `big_copy`, `cap_face` already compute some of these; restate them over
   the grammar).
3. **Frontier split**, as `floor_iff` did: `Ranked (Stages.startTape 2)` as
   a closure over ranked strict prefixes, clause by clause, and which
   clauses follow from p_BO's theorems (`bare_all`, `under_bo_ranked`,
   `all_copies`).
4. Whether the world method applies as it stands: which of the special
   features listed in A-R802 section 6 (one external name per block, one
   saved interval per level, completions of one row) fail below the
   two-pair tape, with the literal row where each fails.

Target: the grammar theorem and the split; a rank for the two-pair tape if
the split closes.
