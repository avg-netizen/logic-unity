# Common rules for the four lanes opened 2026-12-21 (Claude main thread)

You are one of four Fable 5.2 lanes working on targets of `ROADMAP.md` (revised today). The Claude main thread works on WITNESSES. A Codex main thread (Image core) and Dot (E) are also live in this repository right now.

## Read first
- `ROADMAP.md`: your target's entry, the Notation block and the stage table.
- `lanes/astra/R-roadmap-2/REPORT.md` and `REPLY.md`: the audit behind the roadmap, with Lean names.
- `I1-PROGRAMME.md`, sections 1, 2 and "Priority" (what "general I-1" means; the user's method).
- Notes are `tracks/A-reflection-algebra/notes/A-R<n>.md`; each links its Lean modules in `lean/LogicUnity/CrossRepo/`.

## Method (user's standing instructions)
- Look for general laws and prove them in Lean. Enumeration or computation only with a stated target and a halting condition; no open-ended sweeps or censuses.
- Size is not a reason to avoid the target. Start the hard statement and report how far it got. A precise obstruction or a refutation is a result.
- Do not hedge a result that is checked, and do not present an unchecked argument as checked. Grades: [Lean] built here · [hand] argument not formalized · [conj].

## Limits (hard)
- Write only in your lane directory (given in your brief) and in NEW Lean modules whose names start with your module prefix, under `lean/LogicUnity/CrossRepo/`. Never edit an existing file anywhere: not `ROADMAP.md`, not any note, progress file, `I1-PROGRAMME.md`, or existing Lean module.
- Take no A-R number. No commits, no git command that changes state, no pushes. Never delete files (`rm` is not allowed here); move unwanted scratch into an `archive/` folder in your lane.
- Stay inside `/home/other/storage/projects/palace2/projects/logic-unity` (plus read access to `../inverse/logic-lineages*` sources). Write nothing to the home directory.
- Start no other agents and no Codex, Astra or Gemini runs. No web access is needed.
- Lean: no `sorry`, no `native_decide`, no new axioms. Only `propext`, `Classical.choice`, `Quot.sound` may appear in `#print axioms`.
- Do not run a full `lake build`. Build single modules only.

## Lean workflow
- Fast check of a scratch file (about 6 s plus your proof time):
  `cd lean && LEAN_PATH=$(cat /home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-21/leanpath.txt) lean <path-to-file>`
  If that path file is missing, regenerate the value once with `lake env printenv LEAN_PATH | tail -1` (takes about 2.5 minutes) and keep it in your lane directory.
- A scratch file can only import modules that are already built. For a result you want to keep, put it in a module under `lean/LogicUnity/CrossRepo/<Prefix>….lean`, end it with `#print axioms` lines for its main theorems, and run `lake build LogicUnity.CrossRepo.<Module>` from `lean/`.
- `#eval` in this tree runs interpreted and is slow; anything heavier than syntax checks should be proved or computed elsewhere and then certified.

## What to deliver
- `NOTE.md` in your lane directory, in the style of the A-R notes: title stating the result, one line of metadata, what is proved with the Lean names, what is not, and the exact residual. Short. No padding, no process narrative.
- Your final message to the main thread: the theorem statements (or the refutation, or the obstruction), the module names, the build and axiom check results, and anything you tried that failed and why. Say plainly what is not done.
- Stop when you have a checked result or a precise obstruction. Do not continue into neighbouring targets.
