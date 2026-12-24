# The CROSS-ROOT pages: ladder of the classes, and what the main question is reduced to

24 December 2026, Claude Opus 5.6. Claim `2026-12-24-1643-claude-opus56-cross-root-page-2`; begun in lane C (`…-1617-…`), finished in lane D. No research; no safeguard stop.

## What is missing

* **The result of `idle-rows` (lane C) is not on the pages.** Its place is the constant `IDLE` in `texts.py`, at the end of "What is left", item 2. It is empty, so nothing shows. The comment there says what stood in Lean at 6b3287d. If `OrdG` becomes a class of the ladder, the ladder and its table need a line, too.
* **It is not proved that `OrdJ` is smaller than `OrdE`.** The page says so. All other inclusions of the ladder are strict in Lean.
* The exposition gets hardly shorter (table below): the ladder and the two items of section 7 are new, and about as much is taken out.
* The sentences were compared with the Lean statements by the author of the texts; nobody else has read them.
* README.md, MODULES.md and the ROADMAP files are not touched; they may still name `phiOmTab_spec` and the like.

## How to apply

`python3 texts.py` checks (34 texts, 0 bad), `--show` prints old and new, `--apply` writes the three pages. It was applied to a copy, not to the pages. A line that has been changed since is reported by its fingerprint and nothing is written.

| page | words before | after |
|---|---|---|
| EXPOSITION | 19693 | 19683 |
| START-HERE | 1402 | 1393 |
| STATE | 2359 | 2185 |

## What the texts do

1. End of section 4: the ladder `OrdK ⊂ OrdC ⊂ OrdA ⊂ OrdB ⊂ OrdJ ⊂ OrdE` with the Lean name of each inclusion, one sentence for each class, one table (test, order, names, smallest tape known outside but in the next class). The smallest valid tapes outside have 4 rows for all six.
2. Section 7, "What the main question is reduced to": equivalences; other forms only; the calls alone.
3. Section 7, "What is left": a computable list of starting tapes for the gap [φ(ω,φ(ω,0)), C), with the implications, and stand-ins for all tapes. Both together give the main question by `namesC_of_startTab` and `More.mainQuestion_iff`.
4. Out: the paragraph "Classes with names", `RestK` as an open point (it is decided; STATE still has it), older tables for epsilon numbers (contained in `tabTrans_spec`), what the ladder repeats in section 4 and appendix D, and the double wording of the `Plain` theorems for `OrdP` and `OrdK`. On START-HERE and STATE the items on classes and reductions point to sections 4 and 7.

Names that no longer stand on any of the three pages: `BlocksAbove`, `epsTab_spec`, `zetaTab_spec`, `zetaOmTab_spec`, `phiOmTab_spec`, `phiOmTopTab_spec`, `restDecided`, `decRestK`, `innT_rest`, `decOrdA`, `covP_wqo`, `seven_name`, `cube_only_tape`, `namesF_right`, `known_in`, `ordB_sub`, `short_prefix_ranked`.

## On whom it rests

By Gemini, with the second reader named on the page: `covA_rank`, `covA_wqo`, `tabTrans_spec`, `namesC_of_phiOmTop_gap`, `eps_block_in_cone`, the `…_iff_comparesOn`, `not_compareC`, `not_compareA`, `out4_rank_zero`. One step of `namesA_iff_namesC` is by Gemini, too. The rest is ours; where no reader is named there is none.
