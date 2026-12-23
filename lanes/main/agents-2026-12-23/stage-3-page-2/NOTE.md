# Stage 3: the page after audit 23, and the audits' small theorems as modules

23 December 2026, Claude (Opus 5.6). No existing Lean module and not ROADMAP.md was changed.

**1. Three new modules** [Lean]. They contain the proofs of the audits' checks, with the source named in the header.

- `RoadCrossRootMainStageThreeLev`: `omega_not_closed` (audit 21); `lev_low`, `long`, `lev_proper` (22); `lev_lift`, `numb_level_own`, `omega_lt`, `limits_unbounded` (23).
- `RoadCrossRootMainStageThreeEx`: `limits_large`, `no_choice_on_nat`, `common_occurs` (19); `linear_no_choice` (23).
- `RoadCrossRootMainStageThreeCalc`: `minimal_same`, `list_same`, `list_empty` (22); `each_needed` (23).

All names stand in sub-namespaces `MainCoitPart.Page`, `MainMeasMov.Page`, `MainMeasSum.Page`. The reason: `inner-measure-2` declares `def_congr`, `def_mono`, `lev_low` and `lev_lift` in `MainCoitPart` itself, the last two with other statements, and `MainMeasSum` has another `omega_lt`. Changed against the audits: some helpers have new names (`lf` is `lifted`, `pt` is `own`, `same` is `lifted_iff`, `Lim` of audit 19 is `Limits`), and `lev_proper` has a new short proof from `lev_lift`. Not moved: `complete` of audit 19, which nothing on the page needs.

Official build: 3715 jobs, EXIT 0, one linter warning (`scratch/build-summary.log`). All 107 declarations of the three modules use at most `propext`, `Classical.choice`, `Quot.sound` (`scratch/AxStage.log`). Names declared twice, over the 112 `RoadCrossRootMain*` modules and all project modules below them: none, and the one harmless repetition known before (`scratch/dup.log`) [computation].

**2. The page** `lanes/main/stage-3/EXPOSITION.md`.

- All points of audit 23 listed in the target are done: "closed" and ω; the two missing differences and the point on well-ordered iterates in section 9; modules of the two older names; "none can be left out" with `each_needed`, sums open; audits named.
- The commit 37e1eba of `inner-measure-2` came during this work and proves one of the differences in section 9: functions with a number below δ are those whose graph is in L_δ[U] (`numF_lev`), and the assumption on U says exactly that U is a normal measure for L_δ[U] (`normalAt_iff`). Section 7 now says so, and section 9 keeps only L_δ[U] = J_δ[U] as a step by hand. I read these two statements, not the proofs; no audit has covered them, and the page says that the modules are newer than audit 23.
- New on the page as well: `no_choice_on_nat`, `long`, `omega_lt`, `list_same`, `list_empty`, and one more open case for absolute names.

**3. Check file.** `stage-3-names/scratch/names.py` no longer copies proofs from audit folders. `Names.lean`, written again from the page: 109 names from 47 modules, EXIT 0, at most the three usual axioms (`Names.log`).
