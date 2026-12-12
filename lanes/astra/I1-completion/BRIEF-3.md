Read `lanes/astra/I1-common.md` first, including BOTH its update sections
(the supervisor steering of 15:35 CST is new to you), then your reports
`REPORT.md`, `REPORT-2.md`, the notes `A-R742.md`, `A-R747.md`, `A-R762.md`
in `tracks/A-reflection-algebra/notes/`, and the other lane's current report
in `lanes/astra/I1-wide/` (REPORT-2.md if present). Your lane directories
are `lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add
new files; do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-completion/REPORT-3.md`.

# Lane I1-completion, third run: rank p_BO

Run 2 made the target exact and small. p_BO has the raw ranks of the
five-row limit F (`Floor.floor_bo`), and ranking

    base, root at 3, (2,3,4,5)/1, (2,3,5,6)/1

would rank p_BO (`Floor.bo_necessary`, k = 2). Rank one of these, or
isolate precisely why not.

The supervisor's warning applies here in full: Qi announces rank ψ(Ω_ω) for
p_BO, so no induction on a finite tuple (context length, moved name,
source, head, colour) can succeed. Your own proposal at the end of run 2
is the right kind of object: a predicate on tail transformations,
quantified over ranked continuations, that survives recomputing a gap in a
new prefix and selecting one face. Develop it as iterated accessibility:

1. Define the predicate (a reducibility candidate) for the operators that
   actually occur at k = 2: attaching a completed packet, reading one even
   face (`Return.single_even`), and the pair that names a translated
   five-entry row's owner. Prove it is closed under the calls of the k = 2
   trace through the 11-row limit `limit2` and its first positive E.
2. Use the other lane's `AstraA8.attach`/`attach_exact` for the
   completion-free part and your `Packets.M_attach` and `Band.copy_schedule`
   for the rest; say exactly which hypothesis of `attach` fails when a
   completion fires.
3. If k = 2 falls, do F and state the general principle. If it does not,
   give the smallest explicit statement whose proof would finish it, and
   test that statement on bounded data.

No effort on exact trace lengths or on ordinal values.
