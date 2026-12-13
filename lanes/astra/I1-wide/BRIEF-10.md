Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R793.md` and `A-R794.md`, the statements
of `lean/LogicUnity/CrossRepo/RawUnderExact.lean`, and your
`lanes/astra/I1-wide/REPORT-9.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-wide/`
and `lean/LogicUnity/Lanes/AstraA8/` (add new files). Three lanes share this
checkout: leave commits and pushes to the integrating collaborator, and
compile your own modules with `lean`, never a bare `lake build`. Write this
run's report to `lanes/astra/I1-wide/REPORT-10.md` and keep it current as
you go. Quick `blp.py` probes to test a lemma before proving it are welcome.

# Lane I1-wide, tenth run: the split case of `MovingSide`

Run 9 proved `Stationary` well-founded and left
`LateClosure Six ↔ (∀ i, WellFounded (MovingSide .early i) ∧
WellFounded (MovingSide .split i)) ∧ WellFounded Remote`.

1. Your conjecture: the split case descends on the ranked source of the
   interval containing the donor. Pull the piece beginning at the donor's
   third-last entry back through the split call and compare it with the
   strict prefix of W before the donor, accounting for the part of W
   between that entry and the copy source. Probe the comparison in Python
   on literal split pairs before proving it.
2. Then `MovingSide .early`, then `Remote`.
3. Context from the main thread:
   - A-R793, section "Where the attaching induction breaks": in the
     abstract form, the one uncovered case is an interval that starts in
     the context and ends in the tail with its target inside the tail; the
     image step inserts a copy of the receiving tail in the middle. Say
     whether `MovingSide .split` is that case, and whether your insertion
     lemma (`Stationary.insert`) gives the strengthened statement it needs.
   - A-R793 (bounded map): below `Floor.F` the five- and six-entry rows all
     have a leading triple (x, y, z) that is (0, 1, 2) or has row y a
     six-entry row and row z a four-entry row, and the only completion is a
     pair over its own root. `RawUnderExact.ranked_iff_under` makes the
     closure inside `Under Floor.F` equivalent to its rank. If
     `LateClosure Six` resists in general, state which of the three tests
     can occur for rows with that triple structure; a proof restricted to
     that class is enough for p_BO.

Target: `LateClosure Six`, or its restriction to the rows that occur below
`Floor.F`. After each closed test restate the equivalence.
