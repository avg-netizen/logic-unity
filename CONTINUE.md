# Continue here (logic-unity, I-1 sprint)

Written 2026-12-13 by the Claude Code main thread, branch
`work/i1-recovery-20261212` (pushed to `origin`). Read this first, then
`supervisor/runtime/STEERING.md`, then the last sections of
`tracks/A-reflection-algebra/notes/I1-HANDOFF-2026-12-12.md`.

## State of the problem

Open: `Ranked AstraA.Named.bo` (Qi's p_BO), the two-pair rank,
`LateClosure Six`, general I-1. Nothing below settles any of them.

The shortest exact statement of what is left (notes A-R790 to A-R797):

- `RawUnderExact.ranked_iff_under`: for a valid complete P, `Ranked P` is
  equivalent to the one-row closure inside `Under P`, over ranked strict
  prefixes.
- `AstraA9`: the grammar of `Under Floor.F` is proved (`under_floor`,
  rows of at most seven entries),
  `bo_iff_small : Ranked Named.bo ↔ SmallClosure`, and
  `bo_iff_repetition : Ranked Named.bo ↔ Repetition` (k+1 ranked copies
  of a translated book over a ranked bare history give k+2; A-R799).
- Completion lane run 10: `floor_six` removes W4 and W5; BO is equivalent
  to one insertion of a shifted suffix at a live W6 target
  (`floor_insertions`, `floor_roots`).
- Wide lane run 10: `Ranked Named.bo ↔ LongFrame ∧ OverFrame`; clean
  width six alone does not cover `Floor.F`; unrestricted
  `LateClosure Six ↔ AllCrossings ∧ WellFounded RemoteCopy`.

All three lanes end at the same statement: inserting a block at a
boundary when the receiving frame changes. No descent for it is known.
A-R793 has the case table showing where the attaching induction of
A-R742 fails.

## Lanes (Astra = `codex exec -m gpt-6.3-astra -c model_reasoning_effort=high`)

Launch from the repository root, in the background:

```sh
codex exec -s workspace-write --cd . -m gpt-6.3-astra -c model_reasoning_effort=high \
  "$(cat lanes/astra/<lane>/BRIEF-N.md)" < /dev/null > lanes/astra/<lane>/run-N.log 2>&1
```

| Lane | Lean directory | Last filed run | Running when this was written |
| --- | --- | --- | --- |
| `I1-completion` | `AstraA7` | 10 (A-R797) | run 11 (`REPORT-11.md` when done) |
| `I1-wide` | `AstraA8` | 10 (A-R798) | run 11 (`REPORT-11.md` when done) |
| `I1-floor` | `AstraA9` | 2 (A-R799) | run 3 (`REPORT-3.md` when done) |

A lane cannot be messaged; it ends by itself and leaves `REPORT-N.md`
and new Lean files uncommitted. If a `REPORT-N.md` exists with no note
filing it, that run is unfiled.

## Filing a finished run

1. Read `REPORT-N.md`. File from the report; the lane has compiled its own
   modules and checked axioms.
2. `cd lean/verification && python3 check_i1_lanes.py --sync` registers
   A7/A8 modules in the suite and audit (it does not cover `AstraA9`; add
   an import to `i1/Dec12ResearchSuite.lean` by hand). Run it only when no
   A7/A8 lane is mid-run, or it registers half-written files. The
   inventory is in sync through A7 run 10 and A8 run 10.
3. Write the next note `tracks/A-reflection-algebra/notes/A-R7xx.md`
   (next free number: A-R800), add a section to the handoff and an entry
   to `WORKLOG.md`.
4. Commit and push to `origin work/i1-recovery-20261212` (never force).
   Lanes share this checkout and leave git to the integrator.
5. Write the next brief from the lane's own "next step" and relaunch.
   No size caps and no ban on quick `blp.py` probes in briefs.

One centralized check per batch: `lake build` of the lane modules in
`lean/` followed by `lake env lean verification/i1/LaneAxiomAudit.lean`
(done for runs 7–9 at `881a38b`; results in
`lean/verification/results/i1-lanes-runs7-9.*`). `check_i1_lanes.py`
itself cannot run here: `lean/verification` has no dependency checkout
and no Lineages overlay.

## Main thread

The steering asks for direct Lean and mathematics in the main thread,
not only filing. Own files are in `lean/LogicUnity/CrossRepo/`
(`RawRelativeClosure`, `RawRelativeMoving`, `RawUnderExact`,
`RawFloorDeadCap`); compile once with
`LEAN_PATH=$(lake env printenv LEAN_PATH) lean <file>` from `lean/`, then
`lake build <Module>`. Bounded exploration scripts are in
`tracks/A-reflection-algebra/code/i1_floor_*.py`, `i1_row_types.py`.

Open main-thread items:

- A strengthened attaching statement that allows an accessible foreign
  block inserted at the boundary (A-R793, last table row).
- Read Hunter, *Well-Orderedness of the Bashicu Matrix System*
  (arXiv:2307.04606v3, PDF in the vault at
  `_Inbox/gemini/logic-unity/papers/`) against the `Book` copy rules:
  a stable-ordinal rank assignment is a candidate route (A-R796). Parked.
- Whether the dead-cap book of `RawFloorDeadCap` occurs below `Floor.F`.

## Other channels

- **Web Gemini**: memos arrive in the vault at
  `_Inbox/gemini/logic-unity/`. Protocol:
  `_System/Gemini-Collaboration-Protocol.md`. Verify, integrate, prepend a
  Disposition block, move to `processed/`. First memo: A-R796. Do not poll.
- **claudep** (API credits): `lanes/claudep/run.sh NAME CWD [add-dirs]`,
  rules in `lanes/claudep/RULES.md`, one `PROMPT.md` per session
  directory. Twelve sessions so far, $62.17. None running.
- **Lineages** transfers: branch `work/unity-transfers-20261212` in
  `projects/inverse/logic-lineages` (pushed). The I-1 reductions are
  ported there (`lean/Proofs/Dec12/I1/`).
- No work on the openai/math catalogue unless a result bears on Unity.

## Standing rules

Archive, never delete. No paid embedding (`vault_search.py`). No personal
details in external requests. Lean counts only with no `sorry`, no
`native_decide` on universal claims, and axioms within `propext`,
`Classical.choice`, `Quot.sound`. Label bounded computation as such.
