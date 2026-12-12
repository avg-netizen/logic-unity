Read `lanes/astra/I1-common.md` first (both update sections), then your
`REPORT-3.md` and the note `tracks/A-reflection-algebra/notes/A-R772.md`,
and the other lane's latest report in `lanes/astra/I1-wide/` (REPORT-3.md if
present, else REPORT-2.md). Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files; do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-completion/REPORT-4.md`.

# Lane I1-completion, fourth run: prove FourTest

Run 3 reduced "one root, two pairs" (hence p_BO) to `Boundary.FourTest`,
built the reducibility predicate `Red` with closure rules, and proved by
`outside` that the return V, C(d,a), C(d,a+3) is not one of the three
state kinds of the present induction.

Carry out your own conjecture: saved frames that take an argument, a ranked
word of L and B rows that may point to the frame's leading L, with closure
by induction on accessibility of the saved frame transformations. Concretely:

1. Define the enlarged state space so that V, C(d,a), C(d,a+3) and its
   further returns are states. Prove the analogue of `Iterate.Down`'s
   forward and backward rank reflection for it.
2. Prove accessibility of the enlarged transformations, or find the next
   shape that escapes, with a Lean proof that it escapes. If the escaping
   shapes form a recognisable hierarchy (each level needs frames whose
   arguments are frames of the previous level), say so explicitly and
   define the general level: that hierarchy is what an ordinal of the size
   Qi announces for p_BO would look like, and one uniform induction over it
   is the goal, not one more level by hand.
3. Keep the result exact: an equivalence like `four_iff` at each stage.

No effort on trace lengths, ordinal values or bounded search beyond what is
needed to test a definition.
