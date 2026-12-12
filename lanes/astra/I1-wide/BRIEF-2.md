Read `lanes/astra/I1-common.md` first (including its update section), then
your own previous report `lanes/astra/I1-wide/REPORT.md` and the notes
`A-R747.md`, `A-R737.md`, `A-R742.md` in
`tracks/A-reflection-algebra/notes/`. Your lane directories are
`lanes/astra/I1-wide/` and `lean/LogicUnity/Lanes/AstraA8/` (add new files;
do not rewrite the seven filed ones). Write this run's report to
`lanes/astra/I1-wide/REPORT-2.md`.

# Lane I1-wide, second run

Run 1 reduced the clean problem to `LateClosure` (a copied row whose source
jumps strictly past the lower cut), ranked the coloured class, and refuted
the deletion simulation. Continue, with your own judgment about order:

1. Your proposed next step: the gap argument for the /2 jump from a copied
   pair (a,b) to (c,d), keeping the clearance of Z[d,n) through the
   same-source descent at d. Aim at `LateClosure` for the class of clean
   patterns with rows of at most six entries, or at the exact residual.
2. Heads below 3. The clean class excludes them, but A-R737 shows that
   moving a base name is harmless for rows of at most four entries once the
   base rows are treated as ordinary letters (addresses from 1, name 0
   without a row). The two smallest patterns left open by the census are

       base, (0,1,2,3,4)/2, (2,4,5)/1
       base, (0,1,2,3,4)/2, (0,1,4,5)/1

   Their paths stay within rows of at most five entries and, in 400 calls,
   perform no completion: the five-entry rows there are transient rows
   (s0, c, d, i, i+1)/2 that happen to be complete. State and, if possible,
   prove a base-inclusive version of your frontier that covers rows of
   three, four and five entries when no completion fires; decide these two
   patterns if you can. Check the no-completion claim first (it is a capped
   observation), and if completion does fire later, say where.
3. A search for an infinite path remains legitimate: the frontier tells you
   what a minimal failure must look like.

Rows whose M call performs a completion belong to the other lane
(I1-completion, now on its second run); use its `Band.copy_schedule` rather
than redoing it.
