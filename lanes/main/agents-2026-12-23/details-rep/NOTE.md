# details-rep: the long paragraphs on RCA₀ and FINITE PROOF in `ROADMAP-DETAILS.md`, compared with their theorems and cut into points

24 December 2026 · Claude (Opus 5.6), subagent. No new mathematics, no Lean run. The five paragraphs were read sentence by sentence against the statements in the library by name, then rewritten as lead sentence and points with small headings. `ROADMAP-DETAILS.md` itself is not changed; the script writes a patched copy.

**I am the author of** the modules `RoadWeakBaseFin*`, `Kru*`, `Krs*`, `Soc*`, `Bas*`, `Bat*`, `Lst*`. For these the comparison is a check of the text, not a second reading of the theorems.

## Errors and gaps in the old text first

1. **Out of date, the most visible one:** the paragraph "The paper proof over RCA₀ is complete" says that a proof in Lean "stays the ideal and is open". Since 24 December RCA₀ derives in Lean that KT(Σ) gives the well-order of the canonical codes (`rca_main`), as the section below it says. New half-sentence. The quotation of decision 9 is not changed otherwise.
2. **Out of date:** the head of the paragraph on `rep S` had the grade [hand, with constructions in Lean] and "five equivalences are proved in Lean". Now all statements with a name are in Lean in every model of RCA₀; [hand] is only the remark on common lists for one point. The new head says so.
3. **Missing hypotheses:** m ≥ 1 in "for a fixed number m of points … WO(ω^ω)" (`res_iff`) and in the comparison on ℕ with `closed_parts` (`partsM_true`, `partsB_true`, `rebB_lists`); the same value of β in both worlds for `lookB_true`; linear or well-order for the single statements on ω·ξ; at least one place for the minimal copies of patterns that need not be closed (`min_ex`, `min_list`, `om_list`, `idx_fun`, `good_iff_min`).
4. **Too weak:** the lists of minimal copies exist along every good order, not only along well-orders (`min_list`); `idx_fun` is for all infinite good orders.
5. **Imprecise:** "one function for comparison, or for occurrence" is one *set* (`cmp_iff`, `occ_iff`). "Unique reading (`stpUni_prv`)" is: same tape iff equivalent values; unique reading of rows at any levels is only `Bat.unique_reading`. "252 symbols", "322 symbols" are atomic formulas, connectives and quantifiers.
6. **Names that were missing:** `Omc.two_closed` and `Omr.two_closedB` (the images are closed again), the scheme sentences `Hnd.leaN_prv`, `cmpN_prv`, `occN_prv`, `cmpPN_prv`, `minBN_prv`, `retF_all`, `Kru.kt_of_fin`, `revSent_not`, `eqSent_not`; and `Ret.hull_own`, `Ret.hull_min`: the closed set of `hull` is the least one, which `hull` itself does not say.
7. **No theorem quoted in these paragraphs is wrong**, and no name is missing in the library (`srv_ini'` is in a scratch file, as the text says).
8. **`one-list`** (commit 07ea8ea; its texts 2 and 3 are installed since cc5cc0e). They are inside the paragraph on `rep S`, and their content is worked into the new text, in the wording of that lane, with its grades (Lean, no second reader; for one point [hand]). Of its modules I compared only the statements of `srv_top`, `one_list_all`, `one_list_iff`, `samP_iff` with the text; they agree. **In the installed text two hypotheses are missing** for `gap_of_lists` and `terms_of_lists`: least copies exist over both pairs (`Wld`, follows from BΣ⁰₂), and for the gaps the terms agree (`SamT`). The new text has them. This is not a second reading. **Its item 1 also corrects my reading in `details-read`:** "common lists under BΣ⁰₂" said too much, since that there is a list at all is the restriction theorem, which for all β needs WO(ω^(ω²)), too. I had not seen this.
9. Not examined: line 47 and the other long paragraphs that are not about RCA₀ or the finite proof; the paragraphs under "The paper proof", which are short, only for item 1.

## The texts

New texts: `scratch/new65.md` (named map; now two groups, "Strength of the level" and "Strength of the restriction theorem"), `scratch/new232.md` (closed sets), `scratch/new462.md` (toward Lean; the result now comes first), `scratch/new464.md` (calibration). The paragraph "For every base step" is only cut at its sentences, except for item 5; its sentence on what is open is unchanged. Inside the points `lanes/main/agents-2026-12-23/x/NOTE.md` is written N:x, as in `ROADMAP.md`; this is explained where it first occurs in each section.

The names of derivable sentences, which stood in a list at the end of the paragraph on `rep S`, now stand with their theorems.

**To install:** `python3 lanes/main/agents-2026-12-23/details-rep/scratch/texts.py DIR` writes `DIR/ROADMAP-DETAILS.md`. Built from the committed file cc5cc0e. It writes nothing if one of the old paragraphs has changed since then (hash of each). The changes of 7b724aa (reader of `RoadWeakBaseRet*`, m = 0), 6f2ad2a (`Rcm.RCv`, in a passage that is not touched) and cc5cc0e are all in the result. The diff has five places: the paragraph on `rep S`, the one on closed sets, half a sentence in "The paper proof", "For every base step" with "Toward a proof in Lean", and "Calibration".

## Checks

`texts.py`: each old text occurs once; every name in backticks, every path to a note and every grade [hand], [source], [computation] of the old text is in the new one: lost names 0, lost notes 0, bad 0. Longest line 842 characters instead of 14140. The names of theorems in the new texts were looked up in the index of declarations, those of `RoadWeakBaseOnl*` in the files. A lost name would be found by the script, a changed hypothesis would not: for this there is only my reading.
