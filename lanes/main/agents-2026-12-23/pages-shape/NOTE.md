# pages-shape: the Mixed page and the Track A page get appendices

24 December 2026, Claude (Opus 5.6), subagent. The proposals of `../pages-cold/NOTE.md`, carried out as moves. `scratch/shape.py` makes both pages from the old ones (`scratch/*-before.md`) and lists every old sentence that does not occur word for word in the new page.

## Not moved, or not done as proposed

* Nothing went to `lanes/main/weak-base/EXPOSITION.md`. The paragraph on `Rcm.*` could be explained shortly, and the paragraph on tapes that are not canonical is about the ordinary numbers, not about RCA₀. Both are in Appendix B of the Mixed page.
* The pages did not get shorter (Mixed 36747 to 39790 characters, Track A 24362 to 25197). The main text did; new are the pointers, the pieces and the β-calculus.
* The new sentences have had no second reader.

## Mixed page

| Passage | Now |
|---|---|
| Top: readers, print files | Appendix C; at the top two sentences |
| Section 3, the bounds on steps (recognition, comparison, canonical tape) | Appendix A, with a table; in the text "polynomial" and a pointer |
| Section 5, `Rcm.*`; tapes that are not canonical | Appendix B; two sentences and a pointer stay |
| Section 5, "Who has read what" | Appendix C |
| New: pieces, kid blocks, link rows | Appendix B, with the tapes of 46 and 56 rows |
| New: what the ranked β-calculus is, and that only the order of the tapes is used | section 3, "A use"; read from `CarlsonRankedBetaCalculus` (`IFormula`, `CInfRule`, `RankedProd`, `PseudoderivableSet`) and `beta_*` |

*Pieces.* The note `../rows-cover-models/NOTE.md` defines a piece by shapes and names of rows. The page says it by terms: what one `move` adds behind its first term, copies included. `scratch/pieces.py` compares the two on 826 canonical terms: the same rows [computation, no proof].

## Track A page

| Passage | Now |
|---|---|
| Top: print files, readers, names with a star | Appendix B; at the top three sentences |
| Section 5, the program for the third action | Appendix A; one sentence stays |
| Section 5, "A law in place of law 5", "Over all linear orders" | Appendix A; one paragraph stays, which says that the law does not single out patterns |

## Checks

* No name in backquotes is lost on either page. Changed sentences are only: the two on brackets, the lead-in to the canonical tape, the first sentence on the β-calculus, one bracket ("see below", "explained below"), and "this fails" in Appendix B, which now says what fails.
* Sections 4, 6 and 7 of the Mixed page and sections 2, 3, 4 and 6 of the Track A page are unchanged word for word, so the passages on blocked rows are, too.
* No section got another number. References from `ROADMAP.md`, `ROADMAP-DETAILS.md`, the other pages and `finite-paper` still hold; those with a number are to sections 1, 2, 3 and 5 of the Mixed page.
