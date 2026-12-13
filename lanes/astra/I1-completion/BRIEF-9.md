Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R792.md`, the last two sections of
`A-R790.md`, and your `lanes/astra/I1-completion/REPORT-8.md`. You are on
branch `work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files; do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-completion/REPORT-9.md` and keep it current as you go.

Do not commit or push. Compile your own new modules; do not run the
shared gate.

# Lane I1-completion, ninth run: simultaneous substitution at the read at 3

Run 8 ended at `two_frontier : Ranked (Stages.startTape 2) ↔ FrontierTest N`
and `frontier_bo`. The open row is the shifted seven-entry cap; its M child
(`restart_call`, `big_copy`) copies the whole history from row 2 with 0 ↦ a
and 1 ↦ a+2, and a moved eight-entry face copies the same interval with
0 ↦ h, 1 ↦ b. Your conjecture: the closure rule needed is the analogue of
`Layer.child` for two moved base names.

1. Prove that rule: the interval beginning at row 2 acts with both 0 and 1
   supplied by the receiving context, for the cap (names a, a+2) and for a
   face (names h, b inside a later block), including the image of the old
   row 2, the leading pair (h,b,c,c+1)/1. Use the ranked strict prefix from
   `ranked_of_under`: by `assumed_bo_iff` it has content only across the
   whole frontier, so say exactly which transient cases of `FrontierTest N`
   the rule covers and which remain.
2. If the rule closes `FrontierTest N`, conclude `Ranked (Stages.startTape 2)`
   and `Ranked AstraA.Named.bo`. If not, give the remaining statement as an
   equivalence.

One observation from a bounded map of raw descendants (A-R790, not Lean;
`tracks/A-reflection-algebra/code/i1_moving_frontier.py`): below the
two-pair pattern 623 of 1,638 sampled transient prefixes are eight-entry
rows `(0,1,2,3,…)/4` moving two names, as in your `big_copy`; below p_BO
itself 2,042 of 2,057 move only their own head (four-entry rows sending it
to the lower cut; five- and six-entry rows with head at least 3 sending it
above the cut), with 15 exceptions (`(6,2)` rows over four-entry rows and
seven-entry rows). `frontier_bo` has no converse. If the two-name rule
resists, consider whether `ranked_of_under` applied to p_BO or to
`Floor.F` directly avoids the two-name copies, and say what the frontier
there consists of. Do not run a search yourself beyond testing a definition.
