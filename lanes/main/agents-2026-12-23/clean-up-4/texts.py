# texts.py [KEY ...] [--apply]: page texts of clean-up-4, old and new. Without --apply only a check that each old text occurs exactly once; --apply is for the main thread.
# Keys: head, 1, 3, 4, 5, 7, 8 (sections of OPEN-TARGETS.md), 12 (statements of GeminiRecoverUnrelatedMovers, PROVISIONAL and BLOCKED)
import sys
from pathlib import Path
R = Path(__file__).resolve().parents[4]
OT, PG, BL = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:clean-up-4'
T = {}
T['head'] = [
(OT, "**24 December 2026, state of 14:17 CST;** second reader N:read-open-targets. Status only:",
     "**24 December 2026, state of 16:10 CST.** A second reader compared the version of 14:17 with its sources (N:read-open-targets); what was added later names its own check, or says that it has none. Status only:"),
(OT, "Lean names are short; the full ones are in `agents-2026-12-23/open-targets/scratch/Names.log`, except `left_over`, `left_three` and `strict_pin_occurs`, which are in the scratch files of the notes named with them, not in the library.",
     "Lean names are short; the full ones of the first version are in `agents-2026-12-23/open-targets/scratch/Names.log`, later ones in the notes named with them. `left_over`, `left_three` and `strict_pin_occurs` are only in the scratch files of their notes, not in the library."),
(OT, "All second readers named here were sessions of one model, Claude (Opus 5.6).",
     "The second readers were sessions of one model, Claude (Opus 5.6), except where Gemini is named as reader."),
]
T['1'] = [
(OT, "11 more have a rank, but its value is not known (`RoadRankFiveRows`, `RoadRankTopEntries`, `RoadRankThreeLeft`, our own); for the other 145 without a value no theorem was found that gives one. One of the 11 is P = S(2,3,4,5)(2,3,4,5,6); with s the supremum of the starters, its rank is at least s·ω, and the supremum at width 5 at least s·ω + ω (`five_double`, N:three-left). This is a lower bound; it does not decide the case n = 5. Next: the tape P(4,5,6,7)(4,5,6,7,8), the second of a chain D_k at width 5; whether it has a rank is open |",
     "11 more have a rank of unknown value (`RoadRankFiveRows`, `RoadRankTopEntries`, `RoadRankThreeLeft`, our own); for the other 145 no theorem was found that gives a rank. The best lower bound for the supremum at width 5 is s·ω + ω (`five_double`, our own, N:three-left), where s is the supremum of the ranks of one sequence of tapes, the *starters* (`Stages.startTape`). It comes from one of the 11, the tape P with the rows (0,1,2)(0,1,2,3)(0,1,2,3,4)(2,3,4,5)(2,3,4,5,6), and does not decide the case. Whether P followed by (4,5,6,7)(4,5,6,7,8) has a rank is open (blocked row 31) |"),
]
T['3'] = [
(OT, "A failure gives a false fact with a point at S or later that positive copies make true (`last_cut_row`, our own, checked N:read-closure-i). In that subcase an exact form: S = K if and only if, for every finite F from the last cut on, the points of F from S on can be moved arbitrarily late below S by a copy that also keeps, with the points below S held fixed, every fact and every negation of a fact over F whose first point is a positive core below S (`eq_iff_core_heads_kept`, our own, checked N:read-closure-i). Outside that subcase the same holds with every finite F, if the copy also keeps the facts and negations whose first point z < S has S as next positive stage of its next positive stage (`eq_iff_heads_kept`, our own, checked N:read-cofinal). With a last cut, finite sets from the last cut on are enough there too, and of the facts whose first point is no positive core only those with a single point at S or later need to be kept (`posCore_lastCut_eq_iff_kept`, Gemini, checked N:integrate-gemini-3). In both subcases a failure gives one fixed fact, with first point between the last cut and S, whose truth value changes under copies of this kind arbitrarily late below S (`posCore_lastCut_changed_row`, same) |",
     "Exact form, in that subcase: S = K if and only if, for every finite F from the last cut on, the points of F from S on can be moved arbitrarily late below S by a copy that also keeps, with the points below S held fixed, every fact and every negation of a fact over F whose first point is a positive core below S (`eq_iff_core_heads_kept`, our own, checked N:read-closure-i). Outside it the copy must also keep those with a single point at S or later whose first point z < S is no positive core and has S as next positive stage of its next positive stage (`posCore_lastCut_eq_iff_kept`, Gemini, checked N:integrate-gemini-3). In both subcases a failure gives one fixed fact, with first point between the last cut and S, whose truth value changes under such copies arbitrarily late below S (`posCore_lastCut_changed_row`, same) |"),
]
T['4'] = [   # order only: the last sentence of the paragraph belongs to its first
(OT, "These are necessary conditions for S_E < C_E, not sufficient ones. A sufficient condition for S_E = C_E: *walls*,",
     "These are necessary conditions for S_E < C_E, not sufficient ones. To prove S_E = C_E it is enough to exclude all three in the setting of `left_three`; case 1 taken alone does occur, under a normal measure (`strict_pin_occurs`, N:check-closure-e).\n\n**Another way.** A sufficient condition for S_E = C_E: *walls*,"),
(OT, " To prove S_E = C_E it is enough to exclude all three in the setting of `left_three`; case 1 taken alone does occur, under a normal measure (`strict_pin_occurs`, N:check-closure-e).\n\n**Read first.**",
     "\n\n**Read first.**"),
]
T['5'] = [
(OT, " The same for `OrdB`, and for every class made from it by an operation for which a program computes a name of the result from names of the parts (`namesB_iff_namesC`, `names_with_iff`, no second reader yet) |",
     " |\n| `OrdB`: `OrdA`, where some parts that become blocks only after a call are added as blocks | **open**, and again the same question as for `OrdC` (`namesB_iff_namesC`); so for every class made from `OrdB` by an operation for which a program computes a name of the result from names of the parts (`names_with_iff`). On a part of `OrdB` a program for names is known (`namesF_right`) |\n| `OrdE`, which contains `OrdB` (`ordB_sub`): closing rows after any word of steps after any block are added | **open**. The answer is yes exactly if it is yes for `OrdC` and a program computes certain steps to larger epsilon numbers on names, the next epsilon number among them (`ordE_iff`). For `OrdB` and `OrdE` a test for membership ends on every valid tape with a rank (`ordB_test`, `ordE_test`). These two rows: our own, no second reader yet |"),
(OT, "Some lie outside `OrdA`, one with 7 rows (`sevenT_spec`). That one has a known name (`seven_name`, our own, checked N:read-seven-rows). It would be inside if one of its parts counted as a block; that part becomes a block of the class only after a call (`cube_only_tape`). With such blocks added, the class (`OrdB`) still has a test that ends on valid tapes with a rank, and the program for names carries over (`ordB_test`, `namesF_right`, our own, no second reader yet); `farQ` and the four known tapes with 4 rows stay outside. A second operation, the closing row after any word of steps after any block, brings in `farQ` and more tapes (`OrdE`, `known_in`, our own, no second reader yet); that class contains `OrdB` (`ordB_sub`) and has a test that ends on valid tapes with a rank (`ordE_test`, our own, no second reader yet), but no names; by this test 42 of 336 tapes with 7 rows lie outside it, one of them checked in Lean (`outT_spec`) |",
     "Some lie outside `OrdA`: four with 4 rows, all of rank 0; one with 7 rows, which is in `OrdB` and has a known name (`seven_name`, our own, checked N:read-seven-rows); others, which are in `OrdE` (`known_in`). Outside `OrdE` are the four with 4 rows (`four_outE`) and, by the test, 42 of 336 tapes with 7 rows *(computation)*, one of them checked in Lean (`outT_spec`); whether these 42 have a rank was not looked at |"),
(OT, "from a valid limit tape and a name of the rank of one entry, a program finds a name of the rank (`mainQuestion_iff_limitStep`, our own, no second reader yet). Such a program must use the shape of the tape; for computable systems of calls in general there is none, even with ranks ≤ ω·2 (`no_program`, same).",
     "for a valid tape whose rank is the supremum of the ranks of a computable sequence of tapes, a program finds a name of it from the tape and a name of the rank of the first member (`mainQuestion_iff_limitStep`, our own, no second reader yet). Such a program must use the shape of the tape: there is a computable system of other objects, ranked by the same rules with ranks ≤ ω·2, for which no program finds the names (`no_program`, same)."),
]
T['7'] = [
(OT, "these are equal for n ≤ 5, and n ≥ 6 is left (`two_recover_iff_from_six`; all by Gemini, checked N:integrate-gemini-3) |",
     "these are equal for n ≤ 5, and n ≥ 6 is left (`two_recover_iff_from_six`; all by Gemini, checked N:integrate-gemini-3, for n ≤ 5 also " + N + ") |"),
(OT, "**Unchecked.** `GeminiRecoverUnrelatedMovers`, `…2`: by their author, unrelated movers have equal finite atlases up to n = 5.",
     "**Too strong.** The header of `GeminiRecoverUnrelatedMovers` says that it resolves blocked row 12, the whole question. Proved there and in `…2` are the equal tables for n ≤ 5."),
]
T['8'] = [
(OT, "| (a) mainly short levels, below κ⁺ of L[V]; where well-foundedness is only a hypothesis; Łoś's theorem at some cardinals δ | seven points, listed in `ROADMAP.md`, \"Open in ONE MEASURE (a)\".",
     "| (a) a short level (δ below κ⁺ of L[V]) against a long one, V′ on κ′ > δ, κ′ regular and uncountable; the iterate of length κ′ well-founded | the iterate is a level of V′ if V is a normal measure up to κ⁺ of L[V] (`short_normal`), or if some κ₀ < κ′ has a measure V₀ that is normal up to κ₀⁺ of L[V₀] (`short_below`; both our own, no second reader yet). What is left is one definition, `ShortRest` (N:short-below, section 4). For κ = κ′ it can fail (`short_same_kappa`) |\n| (a) the rest: two short levels; where well-foundedness is only a hypothesis; Łoś's theorem at some cardinals δ | listed in `ROADMAP.md`, \"Open in ONE MEASURE (a)\"."),
]
T['12'] = [
(PG, "| 12 | `GeminiRecoverUnrelatedMovers`, `…2` | partial: unrelated movers have equal finite atlases up to n = 5 |",
     "| 12 | `GeminiRecoverUnrelatedMovers`, `…2` | partial: unrelated movers have equal finite atlases up to n = 5. **Statements checked 24 December, " + N + ": hold as stated, for any two movers at any two limit ranks, no further hypothesis.** \"Resolves item #12\" in the first header is too strong |"),
(BL, "`GeminiRecoverUnrelatedMovers`, `...2`, on which the case n ≤ 5 rests, are not read |",
     "The case n ≤ 5 rests on `GeminiRecoverUnrelatedMovers`, `...2`; their statements were read later (" + N + ") |"),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad, 'words of OPEN-TARGETS', len((R/OT).read_text().split()), '->', len(S.get(OT, '').split()))
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
