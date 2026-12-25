# Brief for the five agents, 23 December 2026

Repository: `/home/other/storage/projects/palace2/projects/logic-unity` (own git repository, branch `work/i1-recovery-20261212`, Lean
4.32.0-rc1 + mathlib). Work until your target is settled or you have a precise statement of what is missing; then report.

## Background to read first (only what you need)
- `lanes/main/agents-2026-12-22/cross-root-tree/NOTE.md` (the recursive class: trees `Tr`, steps `Sp`, words `Wd`, `Tr.desc`, `Wd.inc`,
  `Wd.FineW`, reader `treeD`/`treeF`), then `cross-root-same/NOTE.md` (latest state), and the note named in your task.
- Sources with short import names, all compiled: `lanes/main/agents-2026-12-22/cross-root-plain/scratch/*.lean`. The library copies are
  `lean/LogicUnity/CrossRepo/RoadCrossRoot<Name>.lean`. Import chain: … → SameLaw → TreeSyn → TreeRead → TreeFast → TreeAll → … → SameEx →
  SameDrop → SameNorm → SameOrder → SameBack → SamePlan → SameExp → SameRank → SameLex → SameTwo → SameShort; SamePlain imports SameNorm.
- Namespace `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen`. Copy the header (from `namespace` to the `local notation "εF"` line) and the
  `variable` lines from `TreeAll.lean`. Declare `variable {D : Desc} {c : Cnf}` yourself: a bare `D` resolves to another definition.

## Tools (`lanes/main/agents-2026-12-23/tools/`), run from `lanes/main/agents-2026-12-23/<your folder>/scratch`
- `../../tools/check.sh Name [timeout] [chars]`, `../../tools/chain.sh A B C`: check your modules. Import with short names (`import SameTwo`).
- `../../tools/install.sh Name…`: copies to the library as `RoadCrossRoot<Name>.lean`. Use the module prefix given in your task.
- `../../tools/build.sh buildN.log "LogicUnity.CrossRepo.RoadCrossRoot<Name> …"`: the official build, one at a time for all agents; give
  the Bash call a timeout of 600000 ms, and run it once at the end for all your modules together.
- `../../tools/roadmap.py file.txt`: adds your paragraph to `ROADMAP.md` (one line, no pipe character).
- `../../tools/commit.sh "subject" file…`: commits exactly the named files.

## Rules
1. **Additive only.** Do not change existing modules, in particular not `Tree*`: others compile against them. New files with your prefix only.
2. No `sorry`, no `native_decide`, no new axioms. Audit every main theorem with `#print axioms`: at most propext, Classical.choice, Quot.sound.
3. Say exactly what is proved. Grades: [Lean], [hand], [computation], [conj]. State hypotheses and what is not covered. A refutation with a
   Lean-checked counterexample settles a target as well as a proof. Do not weaken a statement silently.
4. Claims: your claim file is already filed in `/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/claims/`. At the end set
   `Status: DONE` or `RELEASED` in it and add `End:` and `Result [Lean]:` lines. Never delete or rename claim files. Stay out of targets
   others hold: rows reader for `rows_rank` and uninscribed steps (Gemini), crossing-omega and unstable bodies (Dot), RECOVER (Gemini),
   RANK width six (Dot). Do not take up: SHELVED items, WALLS3 (until `matrix-lower` is proved in Lean; then reopened by the user, 25 December, and given out by the coordinator), WILKEN-BRIDGE, the "Later" table, MIXED-MINIMA, WITNESSES (F),
   parts/letters/steps of rank below C.
5. Never delete anything under `palace2` (its rules say archive, not delete); do not run `rm` there. Do not edit or commit files you did
   not create, except `ROADMAP.md` through the tool. Never `git add -A`, never push, no branches, no stash, no reset.
6. If a tool call or request is blocked or refused, do **not** try to reach the same thing another way. Stop that line, set the claim to
   `RELEASED` if nothing usable came out, and report it. You will get a different target.
7. Machine: 16 cores, about 13 GB free memory, a slow shared disk. At most one Lean check at a time per agent, no `lake` except through
   `build.sh`, no wide searches over the whole repository or mathlib folder on the slow disk (restrict paths). Computations: aim for a minute.
8. No web requests are needed. Do not put the user's name or e-mail in any file.

## At the end
`NOTE.md` in your folder (what is proved with theorem names, what is not covered, build jobs, audit count), a short
`scratch/build-summary.log`, a `ROADMAP.md` paragraph in the style `**Title, 23 December HH:MM CST [Lean, Claude lane; `Module`]:** …`, claim
closed, commit of your modules, NOTE, your own scratch sources and ROADMAP.md. Large build logs are not committed.
Report in at most 25 lines: main statements exactly as proved (with hypotheses), what is not covered, commit hash, whether build and audit
passed, and the next target you would suggest from what you learned.

## Change of 2026-12-23 01:45 CST: the CROSS-ROOT log

The CROSS-ROOT row of `ROADMAP.md` is now a short summary that only the main thread edits. `tools/roadmap.py <file>` appends your paragraph to
`lanes/main/cross-root/LOG.md`. Commit `LOG.md` with your work, not `ROADMAP.md`. State every hypothesis of a theorem you cite (supported bases, sound
tables, "on tapes of the class"), and say "existence" where there is no program: the second audit (`claims-audit-2/REPORT.md`) found these left out most often.

## Addition of 2026-12-23 04:45 CST: no `rm`

Do not put `rm` into any shell command, not even for a path that does not exist: auto mode refuses the whole command. Leave files where they are; use new
file names instead of clearing old ones.

## Change of 2026-12-23 04:30 CST: no time limit on computations

The user has lifted the limit of about a minute. A search, a kernel check or a run may take as long as the question needs: run long ones in the
background and go on with something else meanwhile. Do not cut a result short, weaken a statement or redesign a program because of running time. Speed is
not a target in itself any more. What stays is care for the shared machine: one official build at a time through the tool, at most two long runs per
agent, and stop a run that passes about 6 GB of memory.

## Change of 2026-12-23 05:00 CST: memory

The machine has far more room than the old rule assumed (its swap is compressed memory, full of old idle data). Ordinary runs: up to 6 GB each, no question
asked. A run that may need more: `tools/bigrun.sh COMMAND...`, up to 16 GB, one at a time for all agents. It stops only its own command, at 16 GB or when
less than 6 GB is left on the machine. Official builds stay one at a time through `build.sh`.

**Scratch (23 December, 22:00).** Large temporary files go on the SSD, under `~/.cache/logic-unity-scratch/<lane>` (`export TMPDIR=~/.cache/logic-unity-scratch`), not in `/tmp`, which lives in memory. `tools/check.sh` waits in a Lean queue shared with the external agents: if it says "lean-slot: waiting", it starts by itself.

**ROADMAP (23 December, 23:25).** `ROADMAP.md` is now a short version; the full sentences with all hypotheses are in `ROADMAP-DETAILS.md`, same headings. Suggest text for both: one or two short sentences for the roadmap, the full statement for the details. Only the main thread edits them.

**Gemini results (user, 24 December 2026):** Gemini has been found to over-claim. No text that rests on a Gemini result goes onto a page, ROADMAP or DETAILS until an agent who is not Gemini has checked it; before that it stands only in `lanes/main/PROVISIONAL-GEMINI.md`. **They may be read and used** (user, the same afternoon): start from the frontier, not from our own last state; check the statements you rely on (definitions, hypotheses, target) and say in the note which part rests on whom. The same holds for Dot and Codex. A module of ours that builds on an unchecked result says so in its head.

**Gemini Web is working again (user, 24 December, 14:25 CST).** Its claims may overlap with ours; that is no conflict. Until the user says that it is done: its new results are not filed, not integrated and not entered on pages, and its claims and files are not touched. Before a new target, look at its claims of today. If it works on the same step as you, finish your step, say in your note where the two overlap, and take no further step there. State of 14:27 CST: Gemini has claimed rows 22, 23 and 25 (with it row 13, `NamesC`); no new target of ours there. State of 14:38 CST: by title also `lift-ord-4` (row 19), `closure-e-first-limit` (26), `recover-two-points` (24) and `rest-decided` (14); nothing new of ours there either.

**Fewer readings (user, 24 December, 14:56 CST).** A result proved in Lean gets no second reader of its own; it goes onto the pages as "no second reader yet" and is built upon. A reader only for a proof by hand that others build on, for a main target that is claimed as settled, and for Gemini results before they go onto pages. Do not suggest further readings in reports.

**Gemini's results, looked at 15:24 CST on 24 December (read-only, by statement, nobody of ours has checked a proof).** In `_Inbox/gemini/logic-unity/`; no pages and no filing until the user says that Gemini is done. You may read and use them after checking the statement, and say so in your note.
- Row 25, partly: `GeminiCrossRootEpsLevel.lean`, a computable table of blocks for all ε_a < φ(ω,0) (`phiOmTab_spec`); `NamesC` follows from a table on [φ(ω,0), C) (`namesC_of_phiOm_gap`; before: from ζ_ω on). `NamesC` stays open.
- Row 18: `GeminiCrossRootRowOrderMonotone.lean`, a tree order on `OrdA`, reported as WQO and monotone for the rank (`covA_wqo`, `covA_rank`).
- Row 14: `restDecided`. Row 26: (ε₀·ω+3)·ω is no wall, walls go on above it. Row 28: the five pairs and (2,16) to `nStar`, under `Leveled`.
- Marked DONE, but the question is open: rows 24, 27, 30. Row 29: the proof in `measure-small-class/NOTE.md` read by Gemini, no error reported, two reasons added.
- Being worked on by Gemini at that time: rows 5, 7, 12, 15, 17 to 22. No new target of ours there.

**Gemini's finished results (user, 24 December, 15:35 CST; replaces "nothing until the user says that Gemini is done").** Gemini's work is not one run to wait for. As soon as a result memo says DONE, its result may be checked, used and integrated if it is useful. Unchanged: before a text goes onto a page, one of us checks what the Lean statement really says (Gemini over-claims; "DONE" in a memo is not enough), and Gemini is named. Claims without a memo, and files still being written, are left alone.

## Where Lean runs (24 December, 23:05)

Work is on branch `main`. Three machines, each with one run of ours at a time; measured with the same module of 300 lines:

| Machine | Command | One module, transfer included | Use |
|---|---|---|---|
| here | `tools/check.sh`, `tools/build.sh` | about 5 s | first choice; official builds |
| T14 | `tools/t14.sh check`, `build` | about 5.5 s | when a run would wait here |
| WSL | `tools/wsl.sh check FILE.lean` | about 6 s | checks of `RoadWeakBase*` modules when both others are busy; at most 9 GB |

The WSL has a copy of the compiled `RoadWeakBase*` modules and all they import. After a build here, `tools/wsl.sh sync` sends the new ones (some seconds). "Unknown identifier" or "object file does not exist" there usually means: sync first. Only a build here counts as official.
