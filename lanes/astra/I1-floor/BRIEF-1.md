Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R790.md` and `A-R793.md`, and the
statements (not proofs) of `lean/LogicUnity/CrossRepo/RawRelativeClosure.lean`
and `lean/LogicUnity/Lanes/AstraA7/Floor.lean`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-floor/`
and `lean/LogicUnity/Lanes/AstraA9/` (new; two other lanes own `AstraA7` and
`AstraA8`, read them freely, do not edit them). Write your report to
`lanes/astra/I1-floor/REPORT-1.md` and keep it current as you go. Leave
commits and pushes to the integrating collaborator (three lanes share this
checkout). Compile your own modules with `lean`, never a bare `lake build`.

# Lane I1-floor, first run: the row grammar of `Under Floor.F`

`RawRelativeClosure.ranked_of_under` reduces `Ranked Floor.F` (hence
`Ranked AstraA.Named.bo`, by `Floor.floor_bo`) to a one-row closure over
ranked prefixes for the transient patterns in `Under Floor.F`. A bounded map
(A-R793) shows that those patterns use four row shapes only, W4, W5, W6 and
the seven-entry cap W7, with no eight-entry row, unlike the two-pair route.
The shape rule of A-R793 holds on 109,566 sampled prefixes but is not closed
under raw calls on its own (`code/i1_floor_invariant.py local K` lists
violating children).

Target, in order:

1. Find an invariant `G : Pat → Prop` that holds of `Floor.F`, is closed
   under base-containing prefixes and under every raw call (deletion,
   successor, limit children for every index, and M with its completions),
   and implies the shape rule. It has to carry the level structure described
   in A-R793: what the triple (x, y, z) of each row points at, and how levels
   nest. Use Python freely to find and test it before proving it:
   `tracks/A-reflection-algebra/code/i1_floor_invariant.py` has a `reach`
   test and a `local` closure test to adapt; a candidate that fails `local`
   on small patterns is not inductive.
2. Prove in Lean `∀ X, Under Floor.F X → G X`.
3. Use it to split the frontier: a theorem of the form
   `Ranked Floor.F ↔ (closure for W4, W5, W6 last rows in G over ranked
   strict prefixes) ∧ (closure for W7 last rows in G over ranked strict
   prefixes)`, each side restricted to `Under Floor.F`, with the exact M
   child of each shape stated as a lemma (A-R793 gives the copy rule for
   each).

If step 1 resists, the next best result is the exact M child of each of the
four shapes in general position inside a pattern satisfying the shape rule
(including when the completion adds a row), as Lean lemmas the other lanes
can use. Report any row shape or completion the bounded map missed.
