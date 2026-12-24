#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-2.
texts.py          : checks for every item that each old text occurs exactly once (edits of one run applied one after another, nothing written)
texts.py 20 18    : the same for these items only (item = row of BLOCKED-OPUS56; 21 stands for 21 and 29 together)
texts.py --apply 20 : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
N = 'N:integrate-gemini-2'
PGA = "\n**Closure, rank, witnesses (rows 2 to 6 and 8)"
T = {}
DONE = []  # entered by the main thread
T['20'] = [
(OT, "other ways are not excluded, and for i = 2 there is no such statement |",
     f"for i = 2 it gives no n above 12 except 16 and n* (`no_rangeU_2_transfer_other_above_12`, Gemini, checked {N}). Other ways are not excluded |"),
(RD, "the transfer by words uᵢ·c gives nothing more below κ₄ for i = 0 and nothing from 8 on for i = 1.",
     f"the transfer by words uᵢ·c gives nothing more below κ₄ for i = 0 and i = 2, and nothing from 8 on for i = 1 (for i = 2: `GeminiTrackAInvAndI2`, second reader {N})."),
(PG, PGA, f"| 20, 28 | `GeminiTrackAInvAndI2` | the transfer by u₂·c gives no n with 12 < n < κ₄ except 16 and n*; a necessary condition mod 16 for single words with uᵢ·a = uᵢ₊₁·a; (0, 7) only under a condition that is open. **Checked 24 December, {N}: holds as stated, under total F (`Leveled`), filed.** `Limit.Exact` and (0, 7) stay open |\n" + PGA),
(BL, "nothing further by this way for i = 0, nothing at all from 8 on for i = 1. Open: how far it goes for i = 2; row 20 |",
     f"nothing further by this way for i = 0, nothing at all from 8 on for i = 1; for i = 2 nothing above 12 beyond the pairs named here (`GeminiTrackAInvAndI2`, checked and filed, {N}). Open: row 20 |"),
]
T['5'] = [
(OT, "For the first such limit, l = (ε₀·ω+3)·ω, it is known:", "For the first one that the older laws do not pass, l = (ε₀·ω+3)·ω, it is known:"),
(PG, "at the first limit of walls, l = (ε₀·ω+3)·ω:", "at the first limit of walls that the older laws do not pass, l = (ε₀·ω+3)·ω:"),
(OT, "Gemini, checked N:integrate-gemini-1); for limits of walls in general it is open.",
     f"Gemini, checked N:integrate-gemini-1). The same step, by ε₀·ω+3, leads on after every (ε₀·ω²)·n with n ≥ 1 (`wall_l1_mul_succ_add_D`). It breaks down at their limit l′ = ε₀·ω³: no point from l′ to l′+ε₀·ω+3 is a wall (`not_wall_lOm_le_add_D`; both Gemini, checked {N}). Where the next wall is, and what happens at later limits, is open."),
(PG, PGA, f"| 5, part | `GeminiClosureELimitWalls` | walls below ε₀·ω³: the pattern repeats with period ε₀·ω²+ε₀·ω+4; at l′ = ε₀·ω³ nothing up to l′+ε₀·ω+3 is guarded or a wall. **Checked 24 December, {N}: holds as stated, without hypotheses, filed.** The place of the next wall is a conjecture in the memo; S_E = C_E stays open |\n" + PGA),
(BL, "section 4 |\n| 6 |", f"section 4. Walls are known below ε₀·ω³; there the step by ε₀·ω+3 breaks down (`GeminiClosureELimitWalls`, checked and filed, {N}) |\n| 6 |"),
(BL, "Open: other limits of walls, and with them row 5 |",
     f"Further up to ε₀·ω³, where this step breaks down (`GeminiClosureELimitWalls`, {N}). Open: the next wall after ε₀·ω³, later limits of walls, and with them row 5 |"),
]
T['18'] = [
(BL, "Open: whether another order read from the rows is monotone beyond `OrdP` and `OrdW` |",
     f"Yes on `OrdA`, for an order on the trees that a parser reads from the tape: decidable, a WQO, monotone for the rank, no hypotheses (`GeminiCrossRootRowOrderMonotone`: `covA_wqo`, `covA_rank`; Gemini, checked and filed, {N}). Open: such an order on all valid tapes |"),
(ST, "- a structural WQO beyond the classes `OrdP` and `OrdW` (there: `covP_wqo`, `covW_wqo`;",
     f"- a structural WQO, monotone for the rank, beyond the class `OrdA` (on `OrdA`: `covA_wqo`, `covA_rank`, an embedding of the trees that a parser reads from the tapes [Lean, by Gemini, second reader {N}]; on `OrdP` and `OrdW`: `covP_wqo`, `covW_wqo`;"),
(EX, "The same holds in `OrdW` [`covL_rank`, `covL_wqo`, `covL_equiv`].",
     f"The same holds in `OrdW` [`covL_rank`, `covL_wqo`, `covL_equiv`]. On the larger class `OrdA` there is a decidable relation of this kind, too: it implies the order of the ranks, and in every infinite sequence of tapes some tape is covered by a later one [`GeminiCrossRootRowOrderMonotone.covA_rank`, `covA_wqo`, by Gemini, second reader {N}]. Whether there, too, tapes of equal rank cover each other is not stated."),
(RM, "a WQO monotone for the rank beyond some classes;", "a WQO monotone for the rank beyond the class `OrdA`;"),
(RD, "A structural WQO that is monotone for the rank beyond the classes `OrdP` and `OrdW` (`covP_wqo`, `covW_wqo`) and the names below C",
     f"A structural WQO that is monotone for the rank beyond the class `OrdA` (`covA_wqo`, `covA_rank`, by Gemini, second reader {N}; on `OrdP` and `OrdW` `covP_wqo`, `covW_wqo`) and the names below C"),
(PG, PGA, f"| 18 | `GeminiCrossRootRowOrderMonotone` | on `OrdA` a decidable WQO that is monotone for the rank, defined by parsing, not through the rank. **Checked 24 December, {N}: holds, without hypotheses, filed.** The 'two-sided obstruction' in the header has no theorem in the file; all valid tapes: open |\n" + PGA),
]
T['21'] = [
(OT, "| (b) a smaller class of such patterns | open |\n",
     f"| (b) such patterns with three moving maps | **no**, as for all patterns: the reduction is in Lean (`compile3_iff_nat`, `compile3_iff_ord`, Gemini, checked {N}), the last steps by hand, the same theorem quoted |\n"
     f"| (b) such patterns with one moving map | along ω a program decides which occur, and lists the minimal copies: by hand, Presburger's theorem quoted (N:measure-small-class, our own, second reading by Gemini, compared in {N}). Longer orders: which patterns occur can change at each ω·k and no more from ω² on (`sepPat_not_occurs_mul`, `one_mover_long_orders_equiv`, Gemini, checked {N}); that it is decidable there, too, is by hand by Gemini, no second reader |\n"
     "| (b) such patterns with two moving maps; a level for a smaller class | open |\n"),
(S3, "So this way is open for smaller classes of patterns only.",
     f"Three moving maps are already enough for this [`compile3_iff_nat`, by Gemini, second reader {N}]. So this way is open for smaller classes of patterns only. For patterns with one moving map a program decides it, also when the map acts on sums *(by hand, Presburger's theorem quoted, N:measure-small-class; second reading by Gemini)*; these patterns have no least copies in general. For two moving maps the question is open."),
(RM, "Smaller classes: blocked row 21.",
     f"This holds already for three moving maps (`compile3_iff_nat`, by Gemini, second reader {N}). With one moving map it is decidable along ω (by hand, N:measure-small-class, second reading by Gemini). Two moving maps, and a level: open, blocked row 21."),
(RD, "while occurrence for all such patterns is undecidable along every infinite ordinal (`compile_iff_ord` [Lean, by Gemini, second reader `check-meas-omega`]; from there by hand, with the MRDP theorem quoted), and no level is defined;",
     f"while occurrence for all such patterns is undecidable along every infinite ordinal (`compile_iff_ord` [Lean, by Gemini, second reader `check-meas-omega`]; from there by hand, with the MRDP theorem quoted), already with three moving maps (`compile3_iff_ord` [Lean, by Gemini, second reader {N}]; the rest as before); with one it is decidable along ω (by hand, N:measure-small-class, second reading by Gemini), and from ω² on the order of the indices makes no difference (`one_mover_long_orders_equiv` [Lean, by Gemini, second reader {N}]); two are open; and no level is defined;"),
(PG, PGA, f"| 21 | `GeminiMeasThreeMovers` | three moving maps with sums are enough for the reduction from equations. **Checked 24 December, {N}: holds as stated, filed.** The last steps are by hand and cite the MRDP theorem; two moving maps: open |\n"
          f"| 21 | `GeminiMeasLongOrders` | one moving map with sums, longer index orders: strict at each ω·k, nothing new from ω² on, for occurrence and minimal copies. **Checked 24 December, {N}: the Lean statements hold as stated, filed.** Section 4 of the memo (decidability there) is by hand and **not read: provisional** |\n"
          f"| 29 | `2026-12-24-1446-gemini-read-small-class`, `GeminiMeasSmallClassAudit` | Gemini as second reader of our N:measure-small-class: holds. The reading covers all steps, its two added reasons are right in form ({N}). The Lean file, filed, has single steps, not the theorem |\n" + PGA),
(BL, "a level for a smaller class: open. Closed patterns with least copies were done before the stop (commit `782a678`) |",
     f"three movers are enough for this (`GeminiMeasThreeMovers`, checked and filed, {N}); one mover along ω: decidable, by hand (N:measure-small-class, row 29). Open: two movers; a level for a smaller class. Closed patterns with least copies were done before the stop (commit `782a678`) |"),
(BL, "| open, no verdict. The proof has **no second reader**. To be read: `agents-2026-12-23/measure-small-class/NOTE.md`, section 3, above all step 3 (6a0bef2); the page texts in its section 7 wait for this. Longer index orders: also open |",
     f"| **done** by Gemini (`2026-12-24-1446-gemini-read-small-class`): the proof holds, two reasons added; that the reading covers every step was compared ({N}). Longer index orders: which patterns occur and which copies are minimal does not change from ω² on (`GeminiMeasLongOrders`, checked and filed, same note); decidability there by hand by Gemini, no second reader |"),
]
T['7'] = [
(BL, "not read, no open item depends on it (N:check-lower-bounds). The general question is open |",
     f"not read, no open item depends on it (N:check-lower-bounds). A family of such bodies, `mstar` among them, has the pointer rank a·ω, as isolated bodies have (`GeminiCrossRootOmegaNonIsolated`, checked and filed, {N}). The general question is open |"),
(ST, "filed as `GeminiCrossRootMstar`, not checked, no open item depends on it, N:check-lower-bounds;",
     f"filed as `GeminiCrossRootMstar`, not checked, no open item depends on it, N:check-lower-bounds; for a family of non-isolated bodies with `mstar` in it the pointer has the rank a·ω, a the rank of the body, `GeminiCrossRootOmegaNonIsolated.omegaPointer_crossing_word_spec` [Lean, by Gemini, second reader {N}];"),
(PG, PGA, f"| 7 | `GeminiCrossRootOmegaNonIsolated` | the ω-pointer has rank a·ω for all bodies built from certified isolated pieces and two crossing blocks, `mstar` among them. **Checked 24 December, {N}: holds as stated, without hypotheses, filed.** Other stable bodies that are not isolated: open |\n" + PGA),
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
