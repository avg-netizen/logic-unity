# Notes to OVERVIEW-MERGED.md

27 December 2026. Written by a language model; no person has checked it. The two drafts it is made from are unchanged:

- **First draft:** `OVERVIEW-AND-GLOSSARY.md` in this folder (26 December, Claude).
- **Codex's revision:** `projects/logic-unity/lanes/main/inbox-2026-12-26/overview/` (26 December), with its own review in `NOTES.md` there.

Paths below are relative to `projects/logic-unity/`; **X** = `lean/LogicUnity/CrossRepo`.

## Why a merged copy

Codex's revision is more up to date. The first draft is closer to the assignment: a reader who knows neither field, and a map of what is done and what is open. Codex's text has no such map, and its diagrams 3, 4 and 5 use terms that a newcomer has not met. So the merged copy has the structure of the first draft, Codex's corrections, and an opening example after Codex's.

## What changed against the first draft

"Read" means that I looked at the Lean statement itself. No proof was read and nothing was compiled by me.

| Change | Source | Checked |
|---|---|---|
| Two freely chosen moving maps are enough for undecidability (was: three) | X`/DotMeasTwoMoversCompilerPackage.lean`, `compiler_spec`, `compiler_ord_spec`; `lanes/main/inbox-2026-12-26/DOT.md` | Read. The step from there to "no program" uses the theorem of Matiyasevich, Robinson, Davis and Putnam and is on paper. The first statement was true, but weaker |
| A pattern can see the measure if it may use a constant and a marking function | X`/GeminiMeasTermCalculus.lean`, `charFn_sees_measure` | Read. The first draft had this only in its notes |
| Comparison is between iterates of one common length, not between the two levels directly | X`/RoadCrossRootMainPlainAle.lean`, `LimitCompareTheta` | Read |
| A fixed rule for the completion step keeps minimal charts minimal | X`/CodexChoiceDirect.lean`, `schedules`; `lanes/main/codex-2026-12-25/choice/RULE.md` | Read; the hypothesis is that F is defined everywhere. It does not give least charts |
| Two points, two maps: also for all powers of the two maps | X`/GeminiRecoverTwoPowerSemigroups.lean`, `fin2_observes_iff_twoPowers` | Read |
| Kruskal's theorem: equivalent, not only sufficient | X`/RoadWeakBaseWoBackIff.lean`, `gf_nd_iff_prv` | Read |
| Orders 4 and higher: minimal coverings are exact up to three points | X`/GeminiWallsAllRowArch.lean`, `exact_all_rows_of_card_le_three` | Read |
| "Predilator" instead of "dilators" | `lanes/main/track-a/EXPOSITION.md`, sections 3 and 4 | Read (text) |
| 2,292 ranks found, not 2,294: two of the 2,294 were only lower bounds | `lanes/main/agents-2026-12-23/width-five-small/NOTE.md`, section 1 | Read (text) |
| Core defined with copies that cannot be moved down, and closed sets | `lanes/main/agents-2026-12-23/one-paper/PAPER.md`, section 2 | Read (text) |
| Diagram 4: new wording for orders 4 and higher and for one measure; two measures (a written plan) separated from strong, Woodin and supercompact (first ideas) | `ROADMAP.md`, stages and TWO MEASURES; `lanes/main/agents-2026-12-23/two-measures-spec/SPEC.md` | Read (text) |
| Diagram 5: one question about measures added | as for `charFn_sees_measure` | |

The files named above are in the library that Codex checked as a whole (`lanes/main/inbox-2026-12-26/checks/CheckUnion.log`: 833 modules, no new axioms). I read that log and did not repeat the check. The equality for order 2 is not covered by it; for that see `NOTES.md`, section 4.

Shortened to make room: the section on hydras (now in the glossary), and single sentences on larger classes with named ranks, on the usual completion choice and on the part that can be built with mathlib alone. The overview has about 1,570 words.

## In Codex's revision only

- The two strengthened theories in its diagram 3 (Z₂ with all true Π⁰₁ sentences, and with all true Σ¹₁ sentences). The merged text says only "all true sentences of a certain simple form"; the exact form is in `lanes/main/agents-2026-12-23/total-f-text/TEXT.md`, section 1.
- A six-rule system for comparing patterns that fails at every order from three on; the diagram of the rule for the completion step; the 96,075 test cases.
- Fuller glossary entries for closed sets, coverings, step length and the formal proof ordinal.

## Still open

Everything in `NOTES.md`, section 4: above all whether the formal definitions behind the order 2 result are the usual ones, and Wilken's smaller bound. The five diagrams were drawn with Mermaid 11.17 and looked at; they were not tried in Obsidian or on GitHub.
