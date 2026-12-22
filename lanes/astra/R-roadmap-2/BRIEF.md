# Lane R-roadmap-2: revise the roadmap to the full I-1 programme (opened 2026-12-21)

You are Astra 6.3 high, co-author of `ROADMAP.md` (17 December, with Claude; your earlier lane is
`lanes/astra/R-roadmap/`). The user has asked the two of us to revise it together. As before: you are a
research collaborator, not a checker. Claude is doing the same sweep in parallel and independently.
Afterwards each reads the other's report, objects, and we settle one roadmap. Form your own judgement first.

## Why a revision

`ROADMAP.md` was last edited 19 December and is filed through A-R1622. The notes are now past A-R2380.
Since then a Codex main thread has filed results continuously, and it works from
`lanes/main/full-i1-2026-12-20/PROGRESS.md`, not from the roadmap. Several Active and Queue entries of the
roadmap appear to be settled (for instance CONE by A-R1800, HEIGHT by A-R1819), and whole bodies of work are
not in it at all (the recursive Mixed calculus, actual rank maps of V_λ and their iteration, the
proof-theoretic thread). The file still says "This file decides what is worked on".

## What to produce

1. **Audit of the present roadmap.** For every Active, Queue, Later and Pruned entry: its state now, with note
   ids. Where an entry is reported settled, open the Lean statement behind the headline and say whether the
   theorem states what the note and the progress report say, with its hypotheses and scope. A headline that
   outruns its theorem is the most useful thing you can find; say so plainly.
2. **What the progress report's "What remains" list gets wrong.** Items missing, items that are not really
   needed by any component, items that cannot be settled as posed.
3. **A proposed target list** for the revised roadmap: Active, Queue, Later, Pruned. For each kept target: the
   statement as far as it can be made exact, the component of `I1-PROGRAMME.md` section 4 that needs it, what
   settles it either way, what it depends on, what it unlocks. Keep the rule of the present roadmap: a target
   needs a named need that nothing already meets; "open" is not a reason.
4. **The stage table**, revised: which stage now meets which part of the completion test in "Where this is
   going", and what each still lacks. Distinguish the restricted moving calculus (Mixed) from unrestricted
   Qi tapes, and equalities of ordinals from translations of names and witnesses.
5. **Decisions that are the user's**, stated as questions with your recommendation.
6. **New intermediate targets** nobody has proposed, if stepping back suggests any.
7. The points on which you expect Claude to disagree, and why you hold them.

## Where to look (places, not a checklist)

Repository root: `/home/other/storage/projects/palace2/projects/logic-unity`.

- `ROADMAP.md`, `I1-PROGRAMME.md` (sections 1 to 4; section 4's table carries history), `CHARTER.md`
- `lanes/main/i1-review-2026-12-19/REPORT.md` (assessment through A-R1622), `PROGRESS.md` (through A-R2266),
  `TRANSFER-2026-12-20.md`
- `lanes/main/full-i1-2026-12-20/PROGRESS.md` (A-R2267 onward; its last sections are the live state)
- `lanes/main/claude-2026-12-21/ALL-ORDERS-BARE-I3.md` and `ROOT-TOWER-REFLECTS.md` (Claude's lane today)
- `tracks/A-reflection-algebra/notes/A-R*.md` (A-R1623 onward are after the roadmap)
- `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/` (who holds what now)
- Lean: `lean/LogicUnity/CrossRepo/`. To check a file quickly without lake's start-up cost:
  `cd lean && LEAN_PATH=$(lake env printenv LEAN_PATH | tail -1) lean <file>`
- sources: `sources/`, and Carlson and Wilken texts under
  `/home/other/storage/projects/palace2/projects/inverse/logic-lineages/{timothy-j-carlson,gunnar-wilken}/text/`

User decisions that stand above any roadmap: the priority and method paragraphs of `I1-PROGRAMME.md`
(Candidate A is the focus while it makes progress; general laws in Lean, no open-ended enumeration); the
SHELVED block (ZFC rank existence, G35, G38); `A = C` demoted (18 December); WALLS3 parked (18 December).

## Standards

- Grade each claim: [Lean] checked here · [source] read in a paper, with the place · [hand] · [conj].
- Say where you are guessing. A short Lean check that decides whether a target belongs is welcome.
- Prefer few targets with exact statements to a long list.

## Limits

Other sessions are working in this repository now (Codex main thread on the Image core, Dot on E). Write only
inside `lanes/astra/R-roadmap-2/`. Do not edit `ROADMAP.md`, any note, any progress file or any Lean module,
do not write claim files, make no commits, start no other agents. Do not run a full `lake build`.

## Output

`REPORT.md` in this directory, main recommendations first, then the sections above. Working files beside it.
