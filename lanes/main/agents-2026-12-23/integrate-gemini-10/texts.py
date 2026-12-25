#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-10.
texts.py [keys]          : checks that every old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new texts
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RD, BL = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP-DETAILS.md', 'lanes/main/BLOCKED-OPUS56.md'
BR = 'lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md'
N = 'N:integrate-gemini-10'
T = {}

CO = '1 ≤ s ≤ k − 2 (`RoadRowCrossing.crossing_row`) [Lean]; missing is that such a crossing does not occur for k ≥ 4 (N:walls3-cover-row, section 4)'
CN = f'1 ≤ s ≤ k − 2 (`RoadRowCrossing.crossing_row`) [Lean]; there is even one with s ≥ 2 (`GeminiWallsCrossingGeTwo.crossing_row_ge_two`) [Lean, by Gemini, checked {N}]. Missing is that crossings with 2 ≤ s ≤ k − 2 do not occur for k ≥ 4; for n = 4 this is one case, b ≤₂ y, not b ≤₃ y, a ≤₄ y (N:walls3-cover-row, section 4; {N}, section 1)'
T['walls'] = [(OT, CO, CN), (RD, CO, CN),
  (BL, '(`RoadRowCrossing.crossing_row`). With the missing statement `HardWallConverseN n` follows for that n.',
   f'(`RoadRowCrossing.crossing_row`). **Settled in part by Gemini, 25 Dec:** there is a crossing with s ≥ 2, so those with s = 1 alone cannot cause a new relation (`GeminiWallsCrossingGeTwo`, checked and filed, {N}). Left: for n = 4 the one case s = 2, for n ≥ 5 the cases 2 ≤ s ≤ k − 2, 4 ≤ k ≤ n. With the missing statement `HardWallConverseN n` follows for that n.')]
OO = '(`two_invariant_pair_iff_coinc`; Gemini, checked N:integrate-gemini-8) |'
T['recover'] = [
  (OT, OO, f'(`two_invariant_pair_iff_coinc`; Gemini, checked N:integrate-gemini-8). Since then also settled: v and u·v for all words, so w and all its left powers; any two words of equal shift (words without ∘ have shift 1) that differ in critical point or at some γₖ. For words of different shift only agreement below a computed κₘ is left to compare, and only at points that are no γₖ (`GeminiRecover{{KappaShiftCoinc,UnequalShiftDominance,SubThresholdDominance,AppCompAdjunction}}`; Gemini, checked {N}, section 2) |'),
  (RD, 'Words such as (w·w)·w are covered by none of these beyond the tables.',
   f'**Two words by their shift [Lean, by Gemini, checked {N}]:** the shift is 1 for the letter, that of b for a·b, and the sum for a∘b. Two words of equal shift always agree somewhere from the larger critical point on (`coinc_of_codeShift_eq`); so all movers show the same patterns on two points if the words differ in critical point or at some γₖ, or are the same map (`two_invariant_of_codeShift_eq`). This holds without conditions for v and u·v, so for w and (w·w)·w (`two_invariant_pair_app_right`). Two words of different shift differ at every point from a computed κₘ on, and only agreement below κₘ is left to compare (`two_invariant_pair_iff_bounded_coinc_of_codeShift_ne`). If they agree at some γₖ there, or a finite list of γₖ excludes agreement, the patterns are the same (`GeminiRecoverSubThresholdDominance`). More pairs: `GeminiRecoverAppCompAdjunction`. On three or more points (w·w)·w is covered by no family beyond the tables.'),
  (BL, 'several families of words on any number of points; checked and filed, N:integrate-gemini-8. Open: n ≥ 7',
   f'several families of words on any number of points; checked and filed, N:integrate-gemini-8. Later on 25 Dec more pairs of words on two points ({N}), nothing new for n ≥ 7. Open: n ≥ 7'),
  (BL, '(`GeminiRecoverAtlasSix`, N:integrate-gemini-8), open from n = 7 on. Nothing from this session.',
   f'(`GeminiRecoverAtlasSix`, N:integrate-gemini-8), open from n = 7 on. For two words, by Gemini, 25 Dec ({N}, section 2): left are words of equal shift and equal critical point that no γₖ tells apart, and words of different shift where the points γₖ below a computed κₘ do not decide whether the two maps agree somewhere. Nothing from this session.'),
  (BR, 'All this, with what repeats what: N:integrate-gemini-8.',
   f'All this, with what repeats what: N:integrate-gemini-8. For two points and two words there is more, by the shift of the words: {N}, section 2.')]
LOGTEXT = f"""**integrate-gemini-10** (25 December 2026, Claude, Opus 5.6) [Lean, by Gemini]. Five modules checked against their memos, built and filed: `GeminiWallsCrossingGeTwo`, `GeminiRecoverKappaShiftCoinc`, `GeminiRecoverUnequalShiftDominance`, `GeminiRecoverSubThresholdDominance`, `GeminiRecoverAppCompAdjunction`. Row 37 is settled in part: a minimal covering that adds a first relation in row k has a crossing with 2 ≤ s ≤ k − 2, so for n = 4 only the case s = 2 is left. That no crossing occurs is not shown, and `HardWallConverseN n` stays open for n ≥ 4. RECOVER: for two points, v and u·v are settled for all words, and other pairs by their shift; three or more points and the tables for n ≥ 7 are unchanged. Three headers said too much and were corrected in the filed copies. Three claims of Gemini without a memo are left for later."""
if __name__ == '__main__':
    a = sys.argv[1:]; ap, sh = '--apply' in a, '--show' in a; ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'--- {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
