Read `lanes/astra/I1-common.md` first (both update sections), then your
`REPORT-4.md` and the note `tracks/A-reflection-algebra/notes/A-R782.md`,
and the other lane's latest report in `lanes/astra/I1-wide/` (the highest
numbered REPORT). Your lane directories are `lanes/astra/I1-completion/`
and `lean/LogicUnity/Lanes/AstraA7/` (add new files; do not rewrite filed
ones). Write this run's report to `lanes/astra/I1-completion/REPORT-5.md`.

# Lane I1-completion, fifth run: the induction uniform in the level

Run 4 proved `FourTest ↔ HigherTest`, defined `Levels.Level k` uniformly,
handled stacks of children with local arguments, and proved (`hierarchy`)
that the next donor has a child of the previous donor inside it.

Do not do level two by hand. The target is one theorem for all k:

1. State the tree-shaped analogue of `Stack.cons_acc`: a node carries an
   argument word and a list of child nodes; a whole-parent copy keeps the
   tree of relative arguments; a child copy duplicates a strictly smaller
   child transformation. The induction should be on a single well-founded
   object built from the accessibility proofs at the nodes (for example
   accessibility of a multiset or lexicographic combination of the node
   transformations, or a nested inductive predicate "all children are
   reducible and the node's word is accessible over them"). Choose the
   form in which the nested return is a strict descent and prove that.
2. Prove the return rule for a retained level-k donor inside a level-(k+1)
   frame, uniformly in k, and conclude `HigherTest` if the paths of the
   k = 2 pattern stay within the levels; or prove that they do not and say
   what replaces `Level`.
3. Settle, if you can, whether the nesting depth along those paths is
   bounded. A bound would let a finite iteration of run 4's method finish;
   unboundedness makes the uniform induction necessary. Either is a result.

Keep every stage an equivalence, as before. No bounded search beyond
testing a definition.
