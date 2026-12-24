# stage3-page: the page for readers, rewritten

23 December 2026, Claude lane (Opus 5.6). Files: `lanes/main/stage-3/EXPOSITION.md` (8200 to 3000 words), `lanes/main/stage-3/STATE.md` (now an index by subject). No module and not ROADMAP.md changed. The old page is `EXPOSITION.md` at commit 73853f4.

## Removed from the page, and where it is now

| Removed | Now |
|---|---|
| Names of measures, Mitchell's order, absolute names | STATE.md, old page |
| Structures with a measure in general; order structure; comparison of their iterates; image measure | STATE.md, old page |
| Hierarchies with one rule, `Long`, `Short`, `pairRule`, "sets of ordinals only" | replaced by the theorems on whole levels; STATE.md, old page |
| "Ample", "number below δ" | ω^δ = δ, ω^(ω^a), "normal at δ" |
| Uniqueness for δ ≥ (2^θ)⁺ | replaced by uniqueness from κ⁺ |
| Łoś's theorem for bounded formulas only, listed as a gap | replaced by `maps_elementary_card`, `exists_bad` |
| Stages: `pi_fix`, `pred_iff`, `agree_club`, `pred_notin` | STATE.md |
| Details of the filter game (`level_iff`, `answers_iff_measure`) | STATE.md |
| Patterns with order and sums, programs without search, which of the maps are needed for recovery | one table and STATE.md |
| Membership: the languages without quantifiers and with fixed sets | one sentence on `undecidable`; STATE.md |

Not taken onto the page, since no second reader has seen them: `coloured-points`, `nform_iff`, `finite_bound`. From `small-levels-2` only what was compared with Lean here: `small_level_exact`, `truth_mem`, `truth_not`, `countable_unique` (statements and definitions `Ptw`, `WfAll`, `UniAll`; not the proofs). They have a dagger, like `gen_least`.

## Choices

- Iterates in section 1 are along well-orders only (audit-combined-2, point 3: along a dense order the clauses of `IsIteration` allow the constant system). The library's iterate for all linear orders is named in STATE.md.
- The page says "basic" for the points 0, 1 and the seeds, which the modules call "closed", because "closed set" is used for something else.
- "B" for the decomposed patterns with infinitely many relations is [hand] in `test-content/NOTE.md`; for `fin` it is proved in `scratch/Extra.lean` (`fin_not_types`).

## Check of the names

`scratch/names.py` takes every name in brackets from the page, finds its one declaration and writes `Names.lean` (78) and `Names2.lean` (2). Both EXIT 0; axioms at most propext, Classical.choice, Quot.sound. `Extra.lean`: `fin_few`, `fin_not_types`, and `least_om` copied from `audit-33/scratch/Movers.lean`. The sentences were compared with the statements by the author of the page; no other reader yet.

Two files are needed because `CoitWeak` and `CoitCtbCol` both declare `MainCoitPart.exists_level` and cannot be imported together. This is a second clash beside the one on `lev_sep` in `audit-combined-2/NOTE.md`.
