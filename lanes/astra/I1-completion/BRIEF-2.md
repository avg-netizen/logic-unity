Read `lanes/astra/I1-common.md` first (including its update section), then
your own previous report `lanes/astra/I1-completion/REPORT.md` and the note
`tracks/A-reflection-algebra/notes/A-R742.md`. Your lane directories are
`lanes/astra/I1-completion/` and `lean/LogicUnity/Lanes/AstraA7/` (add new
files; do not rewrite `Moving.lean` or `Band.lean`, which are filed).
Write this run's report to `lanes/astra/I1-completion/REPORT-2.md`.

# Lane I1-completion, second run

Run 1 ranked a root with one base-moving pair over four-entry histories,
proved that the completions of an M call are read from the old prefix
(`copy_schedule`), and showed that insertion chains are not transported by
the attaching map (`attachment_obstruction`). It ended with a conjecture
and a proposal. Continue from there, with your own judgment about order:

1. The family base, root at 3, k rows (2,3,i,i+1)/1. Prove in Lean the
   stage formula of your report (widths 2k+5), then rank the family for
   all k, or find exactly where the next wide call escapes every tool we
   have.
2. An attaching lemma with completion: treat the even faces and the final
   odd face produced from one row as a unit, let the chain length change
   at attachment, and use `copy_schedule` to compute the new list from the
   prefix. State the side conditions that `mirror_iff` and the obstruction
   force. A proved lemma for one nontrivial family is worth more than a
   general statement with a gap.
3. Histories containing roots (translated roots become five-entry
   transient rows). Qi's p_BO needs this and a six-entry step-2 row; say
   precisely what is missing for the first limit of p_BO.

Rows that need no completion and move a name to a target inside or just
after the copied segment belong to the other lane (I1-wide); do not work on
those except to use its results.
