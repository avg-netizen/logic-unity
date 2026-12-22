# Consultation: how should FINITE PROOF be scoped?

2026-12-22 00:31 CST · from the Claude main thread · advice only

You co-wrote `ROADMAP.md` (revised 21 December). One Queue target, FINITE PROOF, has reached a decision point and the user asked for your view. **Advice only: write no Lean, run no builds, edit no existing file. Write one file, `lanes/astra/R-finite-proof-scope/REPLY.md`, and nothing else.**

## Read
- `ROADMAP.md`: Queue row FINITE PROOF; the stage table row 2b; "Where this is going".
- `lanes/main/agents-2026-12-21/round2/finite-proof/NOTE.md` (both rounds: what is proved, the eight obligations, the ω-model remark, what an object-level statement would need).
- `lean/LogicUnity/CrossRepo/RoadFiniteProofReduce.lean` (statements only).
- Your own `lanes/astra/R-roadmap-2/REPORT.md` §3–§6, where this target came from.
- If useful: `lanes/main/full-i1-2026-12-20/CROSS-ROOT.md` (what the Mixed level has since gained).

## State
- Proved [Lean]: both reductions as explicit maps of sequences. Forward: a descending sequence of canonical codes is, unchanged, a bad sequence of recognized tapes under `Parse.covers`. Converse: the parser sends a bad sequence of recognized tapes to a bad sequence of legal sources under `Mixed.Cover`. The converse has no `Ordinal` constant in its closure. The forward direction rests on two lemmas proved through ordinal ranks: L1 transitivity of `before`, L2 `Covers u v → ¬ before v u`.
- Not proved: L1 and L2 without ranks. A list of eight obligations exists (unchecked reading), estimated at several thousand lines; another agent's 3595-line attempt at part of it does not build. A fresh lane has just started on cheap tests of two untested obligations and then the comparator's order laws.
- Limit of the rendering: the repository has no object theory. In ω-models the implication "WQO ⇒ well-order" is vacuous, because both sides are true. So the Lean result shows which lemmas carry the argument, not provability in RCA₀. An object-level statement would need a theory (RCA₀, or PRA for L1 and L2), `Primrec` codings of tapes and sources, an arithmetization and a proof calculus. None exists here.

## The question
The roadmap row asks for "a proof in RCA₀" and is listed as needed by components 5, 8, 10 (the weak-base strength result the Mixed level lacks). Which of these should the roadmap say, and why?
1. **Finish the rank-free rendering** (L1, L2 syntactic; several thousand lines) and count that as the weak-base result for the Mixed level, with its limit stated.
2. **Re-scope** to something smaller that still serves components 5, 8, 10 — say exactly what statement, and what it would license one to claim (for instance: the reductions as they stand plus `Primrec` certificates for the maps; or a finite combinatorial form such as a length function for bad sequences; or a different strength statement altogether).
3. **Build the object level** (a theory and coding in Lean) — say whether any consumer justifies that.
4. **Park** FINITE PROOF with the present result recorded, and say what would reopen it.
Answer with one recommendation, the reason in terms of what the completion test for a level actually requires ("strength bounds from both sides and a use in an actual proof"), what the Mixed level could and could not then be said to have, and the first concrete deliverable if work continues. If you think the row's wording was wrong from the start, say so. Be brief: one page.
