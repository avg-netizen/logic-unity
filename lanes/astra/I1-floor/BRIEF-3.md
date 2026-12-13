Read `lanes/astra/I1-common.md` first (all sections), then
`tracks/A-reflection-algebra/notes/A-R796.md` to `A-R799.md`, and your
`lanes/astra/I1-floor/REPORT-2.md`. You are on branch
`work/i1-recovery-20261212`. Your lane directories are `lanes/astra/I1-floor/`
and `lean/LogicUnity/Lanes/AstraA9/` (add new files). Three lanes share this
checkout: leave commits and pushes to the integrating collaborator, compile
your own modules with `lean`, never a bare `lake build`, and import the
other lanes' modules freely without editing them. Write this run's report to
`lanes/astra/I1-floor/REPORT-3.md` and keep it current. Python probes with
`blp.py` are welcome.

# Lane I1-floor, third run: `Repetition`

`bo_iff_repetition : Ranked Named.bo ↔ Repetition`, and
`bo_iff_residual`.

1. Your stated next step: eliminate `BreakAtNode` by a stronger induction in
   which the translated suffix starting at the live aim can receive a mobile
   block at its end aimed at the translated aim, with the earlier translated
   prefix retained and intervening blocks between replicas tolerated.
2. Read `Repetition` against the concatenation proof of
   `CrossRepo/RawTransientClosure.lean` (`iterate`, `limit_children`,
   `concat`) and its relative form `RawRelativeClosure.concatK`. `many P h U
   (k+2)` is `iterate` at context `frame P 0 1 2 h`; `concat` handles every
   last row of the appended tail except a transient one, and every row of
   `bodyAt h U` is transient. So the question is what replaces the closure
   hypothesis at a transient row of the **second** block when the first
   block is an identical ranked copy. Two things to try:
   - a simulation: a raw step on the last row of copy k+2 against the same
     step on the last row of copy k+1 (ranked), with the extra copy carried
     as an inert prefix. State exactly which calls read across the boundary
     between copies (these are the only ones where the simulation can fail)
     and what they read.
   - induction on the book U through `Under P`: `RepeatAtEntry` for the raw
     children and prefixes of `U++[rt]` as hypothesis.
3. The other lanes' equivalent forms (A-R798 table): `floor_insertions`
   (completion) and `LongFrame ∧ OverFrame` (wide). If `Repetition` implies
   or is implied by one of them through a short argument, prove it, so that
   the three lanes can work on one statement.
4. A-R796: the dead-cap book (`CrossRepo/RawFloorDeadCap.lean`). Decide
   whether it is in `Under Floor.F`.

Target: `Repetition`, hence `Ranked Named.bo`.
