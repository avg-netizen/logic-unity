Read `lanes/astra/I1-common.md` first (all sections, including the update
of 2026-12-13), then `tracks/A-reflection-algebra/notes/A-R790.md`,
`lean/LogicUnity/CrossRepo/RawRelativeClosure.lean` (statements only), and
your `lanes/astra/I1-completion/REPORT-7.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files; do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-completion/REPORT-8.md` and keep it current as you go.

Do not commit or push. Compile your own new modules; do not run the
shared gate.

# Lane I1-completion, eighth run: the terminal family over a ranked history

Run 7 ended at `four_cofinal : FourTest ↔ CofinalTest N` and named the
missing case: the face is shifted by an external read, the interval before
the new face contains earlier saved copies, and nothing says how that
enlarged interval acts. Your conjecture was that the rule needs "the action
of an arbitrary accessible earlier interval".

That hypothesis is now available. Runs 1–7 forbade assuming a rank for the
saved prefix. `RawRelativeClosure.ranked_of_under` removes the restriction:

```lean
theorem ranked_of_under {P : Pat} (v : Valid P) (s : Stable P)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X) :
    Ranked P
```

`Under P` is the set of raw descendants of P and their base-containing
prefixes. So to rank P it is enough to treat a transient X whose strict
prefix is ranked; every proper prefix of X is then ranked, hence accessible,
and so is every raw descendant of every proper prefix. `relative_ranked`
is the same for any call- and prefix-closed class, if a class with a
sharper invariant than `Under P` is more convenient.

Target, in order of preference:

1. `Ranked AstraA.Named.bo`, through `ranked_of_under` applied to the
   pattern of your choice (bo itself, the five-row limit of
   `Floor.floor_bo`, or the two-pair pattern of `bo_necessary`), or
   through `CofinalTest N` with a ranked-prefix hypothesis added and a
   proof that the weakened test still gives the rank.
2. Failing that, the closure lemma you conjectured, with the interval
   before the face given as an accessible prefix, and the exact remaining
   statement as an equivalence.

In the terminal family the last row is the translated root and its one
raw child is the ranked prefix with one limit row appended. What must be
found is why the passage X.dropLast ↦ X preserves accessibility for the
rows that occur in `Under P`; the ranked prefix gives you accessibility of
every transformation saved inside it, including the copies an external
read places before a shifted face. If the one-row closure fails for some
row shape occurring in `Under P`, say which, with the literal pattern.
No bounded search beyond testing a definition.
