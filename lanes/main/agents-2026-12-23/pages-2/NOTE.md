# pages-2: rules for ranks, critical names, sources

24 December 2026, Claude (Opus 5.6), subagent. Changes in `lanes/main/mixed/EXPOSITION.md` (ac73244) and `lanes/main/track-a/EXPOSITION.md` (01d282a). No new theorem; the new passages have no second reader. Rows of the blocked list are untouched.

## Missing or weak

1. The examples are [computation], by `#eval` with the definitions in Lean (`scratch/Ex.lean`); no theorem states these tapes. That the ranks for all m are 2ᵐ is seen from the first four, and the rank ω of the example is a theorem (`omega_pointer_rank`).
2. The rank of the `move` example is given in words from `move_eq`; there is no shorter name for this ordinal on the page.
3. How a word w gives the number a is still not explained: the page says "computed from the ranks of the kᵢ by the finite word w" and gives an example only for the empty word.
4. The arrow of a word on a critical name is still not described on the Track A page (only the omissions follow from Text 1).
5. *Sources.* All data come from the heads and the reference lists of papers that the project has as text; two lists that name the same paper were compared for Dougherty, Laver, Kruskal and Girard. Nothing was looked up outside. "To be looked up" on the pages: the title of Dougherty's arXiv math/9503204; the paper of Buchholz for the notation in section 2; a source for ptykes and one for idempotent ultrafilters.

## What was done

* **Track A.** Text 1 of `pages-read`, compared again with `Limit.add`, `Limit.Less`, `Limit.active` (printed by `../pages-read/scratch/PageA.lean`): it agrees. F(n) defined in one sentence, as in the introduction of Qi's paper (γ_F(n) = κₙ), so κᵢ has the number F(i). F(4): the computed bound stays; Dougherty's bound is added with its source, `sources/qi-notes-on-laver-tables-arxiv-2501.06733-source.tex`, line 397, not from memory.
* **Mixed.** Copying, completing and the five rules, from `lanes/main/cross-root/EXPOSITION.md`, section 1, compared with `RoadCrossRootPlain`. Example for the rules 1, 3, 4: S (0,1,2,3,4,5)/3 with the tapes for m = 1, 2, 3 and their ranks 2, 4, 8. Example for rule 5: S (2,3,4,5). Rule 2 has no example. The term move s s () () with its 24 rows; the program accepts it and finds it canonical.
* Sources at the end of both pages.

## Still not understandable from outside

Mixed: the test for charts, the terms of the β-calculus, the parts of a tape named in section 5 ("pieces, kid blocks, link rows"), "occurrence" and "agreement" in section 7. Track A: ≤₁, ≤₂ and "least copy", and the rules on finite diagrams.

## Checks

`Ex.lean`, `PageN.lean`, `PageA.lean`: exit 0; axioms at most propext, Classical.choice, Quot.sound.
