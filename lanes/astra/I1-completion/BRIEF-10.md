Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R793.md` and `A-R794.md`, the statements
of `lean/LogicUnity/CrossRepo/RawUnderExact.lean`, and your
`lanes/astra/I1-completion/REPORT-9.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files). Three lanes share this checkout: leave commits and pushes to the
integrating collaborator, and compile your own modules with `lean`, never a
bare `lake build`. Write this run's report to
`lanes/astra/I1-completion/REPORT-10.md` and keep it current as you go.
Quick `blp.py` probes to test a lemma before proving it are welcome.

# Lane I1-completion, tenth run: closure under the repetitions in `floor_suffix`

Run 9 eliminated the two-name copies and left, for BO alone, `floor_suffix`:
finitely many selected suffixes per ranked history, each repeated for
arbitrarily large limit indices.

1. Your stated next step: carry a repetition property for the internal
   target through the `Need.read` constructor, starting with `x = 2 < y`
   (no replay after the pointer), retaining the actual earlier context and
   allowing arbitrary finite shifts of the suffix as in `Extension.repeat`.
   Proving it for the generated requests gives BO directly.
2. Context from the main thread, to use where it helps:
   - `RawUnderExact.ranked_iff_under`: the one-row closure inside `Under P`
     is equivalent to `Ranked P`, so any row shape shown unreachable in
     `Under Floor.F` is removed from the problem. `under_inv` is the
     induction principle for such invariants; `ranked_iff_child` is the
     single-child equivalence for a transient pattern.
   - A-R793 (bounded map, not Lean): below `Floor.F` only four row shapes
     occur, every transient step is a plain interval copy except a pair
     over its own root (which gives the limit row and the cap), and no
     eight-entry row occurs. After your run 9, the rows left there are W4,
     W5 and W6 rows redirecting their own head. If `floor_suffix` can be
     restated over those three copy rules, do so. Lane `I1-floor`
     (`AstraA9`) is proving the grammar invariant; do not duplicate it.

Target: `Ranked AstraA.Named.bo`. If the repetition property fails for some
generated request, give the literal pattern.
