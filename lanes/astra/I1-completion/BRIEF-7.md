Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R789.md`, your
`lanes/astra/I1-completion/REPORT-6-RECOVERY.md`, and the last two sections
of `tracks/A-reflection-algebra/notes/I1-HANDOFF-2026-12-12.md`. You are on
branch `work/i1-recovery-20261212`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files; do not rewrite filed ones). Write this run's report to
`lanes/astra/I1-completion/REPORT-7.md` and keep it current as you go.

Do not commit or push: the integrating collaborator runs the gate
(`lean/verification/check_i1_lanes.py`) and publishes. Do compile your own
new modules.

# Lane I1-completion, seventh run: the one terminal family

`four_stem_bare_terminal : FourTest ↔ StemBareTerminalTest`. The terminal
suffix is one retained face followed by one bare child, over an unbounded
saved history W, and `stem_root_without_tree_stock` shows that finite-tree
stock fails exactly there (the saved suffix at the root cut is one row;
`Has` needs three; `Less.release` goes through `Tower.Ready.wide`).

Target: rank that family, i.e. prove `StemBareTerminalTest`, which gives
`FourTest` and hence `Ranked` of Qi's p_BO (`higher_bo` route). Two routes
are named in the handoff; choose, or find a third:

1. A strict activation/restoration comparison that carries the saved
   `StemHistory` through the one-row terminal: when the retained face is
   used, the older saved history is activated, and the opened outputs must
   be bounded by something already accessible. State the comparison as an
   equivalence if you can, in the style of the earlier reductions.
2. An earlier-cut reparse: read the terminal not at its own root cut but
   at an earlier cut in W where a parent with at least three retained rows
   exists, so that the existing `Less` order applies.

`literal_unbounded_depth` says minimum nesting depth is unbounded in one
fixed context, so the induction cannot be on depth. It must be on the
accessibility of the saved transformations themselves. If the family
resists, isolate the exact statement whose proof would finish it and prove
that it is equivalent to `StemBareTerminalTest`. No rank of the saved
prefix may be assumed. No bounded search beyond testing a definition.
