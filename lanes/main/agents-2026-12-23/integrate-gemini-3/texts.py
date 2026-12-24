#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-3.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py 4 24     : the same for these items only (item = row of BLOCKED-OPUS56; 27 stands for rows 2, 8, 27)
texts.py --apply 4 : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP-DETAILS.md'
RM = 'ROADMAP.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:integrate-gemini-3'
T = {}
DONE = []
T['4'] = [
(OT, "whose first point z < S has S as next positive stage of its next positive stage (`eq_iff_heads_kept`, our own, checked N:read-cofinal) |",
     "whose first point z < S has S as next positive stage of its next positive stage (`eq_iff_heads_kept`, our own, checked N:read-cofinal). "
     "With a last cut, finite sets from the last cut on are enough there too, and of the facts whose first point is no positive core only those with a single point at S or later need to be kept (`posCore_lastCut_eq_iff_kept`, Gemini, checked " + N + "). "
     "In both subcases a failure gives one fixed fact, with first point between the last cut and S, whose truth value changes under copies of this kind arbitrarily late below S (`posCore_lastCut_changed_row`, same) |"),
(RD, "This says where a failure must show; it does not make the case smaller. Of Dot's round on I",
     "This says where a failure must show; it does not make the case smaller. For every last cut a with S a positive core, also outside class I, S < K gives one row with head in [a, S) that changes its truth value for signed copies arbitrarily late below S; if the head is no positive core, only the last point of the row is S or later, and the row is either false at S and true cofinally below S, or true at S and false cofinally below S (`posCore_lastCut_changed_row`, `GeminiClosureILastCutHeads` [Lean], by Gemini, second reader " + N + "). The second possibility cannot occur if cuts are cofinal below S (`not_oscillates_of_cutLimit`). Of Dot's round on I"),
(BL, "hold (second reader N:check-closure-i); what is left stands there, section 3 |",
     "hold (second reader N:check-closure-i); what is left stands there, section 3. `GeminiClosureILastCutHeads` holds and is filed (" + N + "): the exact form of a failure also outside class I; no case excluded |"),
(PG, "**Checked 24 December, N:check-witness-forward:**",
     "**Checked 24 December, " + N + " (row 4):** `GeminiClosureILastCutHeads` holds as stated and is filed. At a last cut it carries our exact form of a failure from class I over to all cases with S a positive core. The form with ultrafilters is the same condition in other words. The memo says more in two places: that a head which is a positive core equals the last cut, and that `lateCoherent_disagrees_of_gap` gives a broken row; neither is in the Lean statements. S = K stays open.\n\n"
     "**Checked 24 December, N:check-witness-forward:**"),
]
T['27'] = [
(OT, "| raised, n = 4d, the triple exists (for d ≥ 4 no result found that decides whether it does) | **first open case of this family**: the comparison at one height (`window_four_iff`, Gemini, statement read) |",
     "| raised, n = 4d, the triple exists | **first open case of this family**: the comparison at one height (`window_four_iff`, Gemini, statement read; `window_four_iff_slice`, Gemini, checked " + N + "). Whether the triple exists: for d = 2 yes (`fork_d2`, same), but there no tape of the family has a request, so nothing is to be shown; for d ≥ 4 open. For d = 4 the shortcut through the smaller triple 16 ↦ 256 ↦ 65536 is closed, for this one does not exist (`not_triple_16_256_65536`, same); the triple itself is not decided by this |"),
(OT, "`…SplitBound` is unfinished: none of the three results in its header is proved in it.",
     "`…SplitBound` is unfinished; the three results of its header are now proved in `GeminiWitnessForwardSplitBoundComplete` (Gemini, checked " + N + "), and they settle no new case."),
(RD, "The Gemini modules of 23 December reword and narrow this comparison and settle no further case.",
     "The Gemini modules of 23 and 24 December reword and narrow this comparison and settle no further case (the last two read by " + N + "). The triple tower k ↦ tower (k+1) ↦ tower (k+2), with tower k = 2^(2^k), exists for k = 1 and not for k = 0 and k = 2 (`force_short_zero`, `force_short_one`, `force_short_two` [Lean, by Gemini, same reader]); k ≥ 3 is open."),
(PG, "`GeminiWitnessForwardSplitBound` is an unfinished file: the three results of its header are not in it, its only theorem is a repetition.",
     "`GeminiWitnessForwardSplitBound` is an unfinished file: the three results of its header are not in it, its only theorem is a repetition. **Later, " + N + ":** `GeminiWitnessForwardSplitBoundComplete` proves them, one in a weaker wording than the header (there is a bad row with the bound, not: every one), mostly under `Leveled`; `GeminiWitnessForwardFirstCase` decides `Force.short k` for k = 0, 1, 2. Both hold as stated and are filed; (F) stays open."),
(BL, "checked (N:check-witness-forward); no new case settled; (F) open |",
     "checked (N:check-witness-forward, " + N + "); no new case settled; (F) open |"),
(BL, "| open; nothing computed or written. State: N:check-witness-forward, sections 2 to 4 |",
     "| partly answered by Gemini (`GeminiWitnessForwardFirstCase`), checked and filed (" + N + "): for d = 2 the triple exists, without content for (F); for d = 4, the smallest case with content (q = 32, n = 16), it is open, only the shortcut through 16 ↦ 256 ↦ 65536 is refuted |"),
]
T['24'] = [
(OT, "| two or more points, for movers not related in this way | **open** |",
     "| two points, for movers not related in this way | the same patterns if no word of the pattern sends one point to the other (`two_invariant_of_no_edge`), and for every pattern with one word only (`two_invariant_singleton`). In general **open**; it is equivalent to equality of certain finite tables for every n (`two_recover_iff_eqBandAtlas`), these are equal for n ≤ 5, and n ≥ 6 is left (`two_recover_iff_from_six`; all by Gemini, checked " + N + ") |\n"
     "| three or more points, for movers not related in this way | **open** |"),
(RD, "This case has no equation a(x) = y with x ≠ y, so it says little about more points.",
     "This case has no equation a(x) = y with x ≠ y, so it says little about more points.\n\n"
     "**Two points [Lean, by Gemini, second reader " + N + "]** (`GeminiRecoverTwoPoints`): any two movers, at any two limit ranks, show the same patterns on two points if no word of the finite set W sends one point to the other (`two_invariant_of_no_edge`), and for every W with one word (`two_invariant_singleton`). For all finite W together, the patterns of z occur for z' if and only if the finite sets `EqBandAtlas z n` are contained in those of z' for all n (`two_recover_iff_eqBandAtlas`); they are equal for n ≤ 5, so n ≥ 6 is left (`two_recover_iff_from_six`). Critical names are not enough here: one pattern with three words occurs for every mover, but never on its critical names (`two_not_named_witness`)."),
(RD, "show the same finite patterns on two or more points; an invariant for the full class",
     "show the same finite patterns on two or more points (on two points: from n = 6 on, see above); an invariant for the full class"),
(BL, "| open; no file or proof from this session. The check of Gemini's two modules on the same question (`GeminiRecoverUnrelatedMovers`, `...2`) was asked for after the stop and not started |",
     "| partly answered by Gemini (`GeminiRecoverTwoPoints`), checked by its statements and filed (" + N + "): patterns without a word from one point to the other, and patterns with one word; the rest is equivalent to a statement on finite tables, true for n ≤ 5, open from n = 6 on. Nothing from this session. `GeminiRecoverUnrelatedMovers`, `...2`, on which the case n ≤ 5 rests, are not read |"),
(PG, "| 12 | `GeminiRecoverUnrelatedMovers`, `…2` | partial: unrelated movers have equal finite atlases up to n = 5 |",
     "| 12 | `GeminiRecoverUnrelatedMovers`, `…2` | partial: unrelated movers have equal finite atlases up to n = 5 |\n"
     "| 24 | `GeminiRecoverTwoPoints` | partial: two points. **Checked 24 December, " + N + ": holds as stated, without hypotheses on the movers, filed.** Open from n = 6 on; the memo says so |"),
]
T['15'] = [
(PG, "and the header of the second module has wrong numbers (N:check-lower-bounds) |",
     "and the header of the second module has wrong numbers (N:check-lower-bounds). **New, 24 December, provisional:** a proof by hand that no tape of the recursive class has a row of 7 entries, and with it the exact bound for one call from L = 22 on. Not read; the Lean draft does not compile and has only a first lemma (" + N + ") |"),
(BL, "for the exact constant one statement on rows of 7 entries is missing |",
     "for the exact constant one statement on rows of 7 entries is missing; Gemini has a proof of it by hand, not read (" + N + ") |"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
