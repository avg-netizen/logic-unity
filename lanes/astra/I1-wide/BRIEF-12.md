Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R800.md` and `A-R801.md`, your
`lanes/astra/I1-wide/REPORT-11.md`, and the completion lane's
`lanes/astra/I1-completion/REPORT-11.md` (the world method: `World`, `Red`,
`Moves`, `Block`, `Layer.child`, `bare_acts`). You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-wide/`
and `lean/LogicUnity/Lanes/AstraA8/` (add new files). Three lanes share this
checkout: leave commits and pushes to the integrating collaborator, compile
your own modules with `lean`, never a bare `lake build`, and import the
other lanes' modules freely without editing them. Write this run's report to
`lanes/astra/I1-wide/REPORT-12.md` and keep it current. Python probes with
`blp.py` are welcome.

# Lane I1-wide, twelfth run: rows of arbitrary width

p_BO is ranked (A-R800, A-R801). The completion lane is on the two-pair
tape. Your lane takes the direction general I-1 needs.

1. **Clean width six by the world method.** `LateClosure Six ↔ Squares ∧
   TwoDonors` is open by the cut-test route. Try the other route: define
   blocks, stems and layers for clean six-entry rows in persistent worlds
   and prove `LateClosure Six` by a `Layer.child`-style induction, as
   `bare_acts` does for the floor. Say which of `Squares`, `TwoDonors` it
   settles.
2. **Arbitrary width.** A-R801's bounded map: below p_init the row width,
   the number of names one transient row moves, and the number of rows one
   completion inserts all grow without bound (25 entries, ten names, ten
   rows within 116 descendants). State the copy rule and the completion
   rule for a row of arbitrary width as Lean lemmas in general position
   (the generalization of `AstraA9.M_w4…M_w7`: which names move where, which
   rows a completion inserts and with what entries), and say what `Clear`,
   `Moves` and `World.push` must become when a row carries k external names
   instead of one. A correct general statement of the two rules, with the
   width-seven cases recovered as instances, is the target; a rank theorem
   for a class of wide rows is a bonus.
3. Keep `Squares` and `TwoDonors` as stated; do not spend the run on the
   cut-test route unless item 1 shows the world method cannot apply.

General I-1 is `∀ P, Valid P → Ranked P` (`CrossRepo/RawTransientClosure`,
`RawUnderExact.ranked_iff_under`).
