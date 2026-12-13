Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R800.md` and your
`lanes/astra/I1-completion/REPORT-11.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files). Three lanes share this checkout: leave commits and pushes to the
integrating collaborator, compile your own modules with `lean`, never a bare
`lake build`, and import the other lanes' modules freely without editing
them. Write this run's report to `lanes/astra/I1-completion/REPORT-12.md`
and keep it current. Python probes with `blp.py` are welcome.

# Lane I1-completion, twelfth run: beyond p_BO with the world method

Run 11 proved `bo_ranked : Ranked Named.bo` by induction on pair count
uniformly over worlds of saved receivers. The integrator rebuilt the sixteen
modules from source and pinned the statement on the literal rows
(`verification/i1/BoRankedPin.lean`).

In order:

1. **The two-pair start tape**, your stated next step:
   `Ranked (Stages.startTape 2)`, by a counterpart of `frame` for the run-9
   restart with an intervening pair, starting with the translated restart
   prefix in a pushed world. `two_remainder` and `two_frontier` are the
   exact forms. Then `Stages.startTape k` for every k, if the same induction
   carries.
2. **How far the method reaches.** State the most general class of patterns
   for which `Red`/`Block`/`Layer` in persistent worlds give a rank with the
   present rules, as a theorem with a syntactic hypothesis (for example: all
   books of the floor grammar `AstraA9.G` over a ranked bare history; all
   valid complete patterns whose rows have one of the four shapes). The
   floor lane's `under_floor`, `M_w4…M_w7` and the wide lane's clean
   width-six class are the candidates to cover.
3. **General I-1** is `∀ P, Valid P → Ranked P`, equivalent to
   `TransientClosure` (`CrossRepo/RawTransientClosure.lean`) and, per
   pattern, to the one-row closure in `Under P`
   (`RawUnderExact.ranked_iff_under`). Say which transient rows the world
   method does not yet handle (rows with more than seven entries, moved
   faces, completions inserting more than one row) and give the first
   literal pattern outside its reach.
4. p_init (`AstraA.Named.init`) only if 1–3 are done; do not unroll its
   trace.

No identification of ordinals is asked for.
