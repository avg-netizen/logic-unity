# F2: does closure under application change rank? (the moving-embedding gap)

Read `lanes/claudep/RULES.md` first and follow it. Fresh session on a small API balance: read only what you need, stop at the halting condition. Lean only in NEW files `lean/LogicUnity/CrossRepo/AppRank*.lean`; report to `lanes/claudep/F2-application-rank/REPORT.md`. Edit no existing file. Build only your own modules (`lake build LogicUnity.CrossRepo.AppRank...` from `lean/`, under `timeout`).

## Background (read only these first)
- `tracks/A-reflection-algebra/notes/I1-STEERING-FABLE-2026-12-15.md` §4 and lane 4 of §6 (the question).
- `tracks/A-reflection-algebra/notes/A-R1003.md` and `lean/LogicUnity/CrossRepo/LaverFBridge.lean`: a Qi pattern records only the row-image law of application; growth of realizations comes from closure under application (`P1Realization.span` vs `p1_bare_realization`); the self-applicative extension `LevelSystem` on leveled terms, with `wf_on_leveled` unconditional.
- Candidate A basics as needed: Qi's patterns `Pat`, `HasRankRaw`, `rawStep` (grep `LogicUnity/TrackA/Raw`), and Qi's first successor pattern p₁ (find its definition by grep in LaverFBridge or the files it imports).

## Question
Nothing proved so far in the programme depends on an embedding moving an ordinal. Is that growth visible to RANK, not just to realization size? Precisely: for Qi's first successor pattern p₁ (and its first two successors in Qi's sequence, no more), compare the rank order on its rows computed in the self-applicative extension (LevelSystem, on leveled terms) with its plain Candidate A rank order (HasRankRaw / the existing rank of p₁'s rows).

## Deliverables
1. First, a half-page PRECISE statement in REPORT.md: what "the rank order on rows in the self-applicative extension" means as a Lean definition built from existing LaverFBridge objects, and what "agrees with" means. If the notion is not definable from existing objects without a design choice, state the choice and why.
2. Then prove agreement for p₁ (and its two successors) in Lean, or exhibit the first disagreement in Lean.
3. If agreement holds and the argument is general, state (and if cheap prove) the general theorem "ranks are blind to application" — a sharp negative result; if a disagreement appears, it is the first ordinal invariant that sees a moving embedding — say so plainly.

## Halting
Stop at p₁ and its first two successors; no census. Integrity: no `sorry`, no `native_decide` on universal claims, standard axioms; put `#print axioms` lines for main theorems at the end of each file. Grade every claim Lean / paper / conjecture. REPORT.md: statement, results, build status, axioms, what failed, single next step. Final message: five-line summary.
