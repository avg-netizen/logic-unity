# Round 2 (opened 2026-12-21, 16:27 CST): additions to COMMON.md

Read `COMMON.md` in this folder first; all of its rules apply. This file adds what changed.

## Results of round 1 (read the one that concerns you; each has a NOTE.md with Lean names)
- `rank-a/NOTE.md` — RANK test (a) settled: a valid stable tape has rank exactly H, outside the Mixed language; H + ε₀ ≤ U; the diagonal of a tail change is a sound tail change. Modules `RoadRankADiagonal`, `RoadRankAChain`.
- `rank-b/NOTE.md` — RANK test (b) reduced: tapes with rows of length ≤ n rank below the display start bₙ₊₁; every known witness is below b₇; residual question (W): is some fixed row length cofinal in U. Modules `RoadRankBNarrow`, `RoadRankBDecide`.
- `cross-root/NOTE.md` — CROSS-ROOT: sound translation on children of accepted names; on Mixed inputs the equal-rank search halts only at rank C; missing rank calculus stated. Modules `RoadCrossRootLiteral`, `RoadCrossRootMixed`.
- `../claude-2026-12-21/witnesses/NOTE.md` — WITNESSES: the one-transition test cannot be run by table search; reduced to agreement of the witnesses of a suitable row on its requests; table evidence and its limits.
- `ROADMAP.md` is updated for all of these (RANK entry, CROSS-ROOT row).
- The round-1 modules are now existing files: do not edit them. Import them freely.

## Machine load (new, hard rule)
Swap on this machine is full. Run at most ONE Lean or lake process at a time in your lane, never in parallel, and no table or search program that needs more than about 2 GB. A Lean invocation may take several minutes; plan for few, well-prepared builds rather than many small ones.

## Added 16:47 CST
- The Codex main thread worked on WITNESSES at the same time: `lanes/main/full-i1-2026-12-20/WITNESSES.md`, A-R2388–A-R2395, modules `RealizeCompletion*`. Rigidity of replies is refuted there; the main thread's `RoadWitnessReduce*` duplicates A-R2388.
- FINITE PROOF belongs to agy (claim of 16:20 CST). No lane of ours works on it.
- Before starting anything not in your brief, read `_Inbox/gemini/logic-unity/claims/` for today's files.
