#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-11.
texts.py [keys]          : checks that every old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new texts
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD, BL = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md', 'lanes/main/BLOCKED-OPUS56.md'
BR = 'lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md'
N = 'N:integrate-gemini-11'
T = {}
T['two'] = [
  (OT, 'Also settled, for all words w and u: patterns whose words are composed from w, w·w, w·(w·w), … (`two_invariant_towerMonoid`), and the pairs w and w∘u, w and u∘w, w·u and w∘u, w and w·(w∘u), w and w·(u∘w). For two words with different critical points all patterns are the same for both movers if and only if both movers, or neither, have a point from the larger critical point on where the two words agree (`two_invariant_pair_iff_coinc`; Gemini, checked N:integrate-gemini-8). Since then also settled: v and u·v for all words, so w and all its left powers; any two words of equal shift (words without ∘ have shift 1) that differ in critical point or at some γₖ. For words of different shift only agreement below a computed κₘ is left to compare, and only at points that are no γₖ (`GeminiRecover{KappaShiftCoinc,UnequalShiftDominance,SubThresholdDominance,AppCompAdjunction}`; Gemini, checked N:integrate-gemini-10, section 2)',
   'For two words (Gemini, checked N:integrate-gemini-8, 10, 11): **settled** are words of equal shift that differ in critical point or at some γₖ, and words of different shift for which finitely many γₖ show that the two maps agree at some point from the larger critical point on, or at none; many families of pairs are proved to be of these kinds. **Left** are the pairs that no γₖ is known to decide: words with equal shift and equal critical point, such as u∘v and v∘u for some u, v, and words of different shift, such as w∘w and the fifth left power of w. (The shift is 1 for the letter, that of b for a·b, the sum for a∘b.)'),
  (RD, 'On two points: words composed from w, w·w, w·(w·w), … (`two_invariant_towerMonoid`), and several kinds of pairs (`GeminiRecover{CompCoinc,AppCompTowerCoinc,AppPrefixCancel,AppCoinc}`). For two words with different critical points the question is whether the two maps agree somewhere from the larger critical point on (`two_invariant_pair_iff_coinc`). **Two words by their shift [Lean, by Gemini, checked N:integrate-gemini-10]:** the shift is 1 for the letter, that of b for a·b, and the sum for a∘b. Two words of equal shift always agree somewhere from the larger critical point on (`coinc_of_codeShift_eq`); so all movers show the same patterns on two points if the words differ in critical point or at some γₖ, or are the same map (`two_invariant_of_codeShift_eq`). This holds without conditions for v and u·v, so for w and (w·w)·w (`two_invariant_pair_app_right`). Two words of different shift differ at every point from a computed κₘ on, and only agreement below κₘ is left to compare (`two_invariant_pair_iff_bounded_coinc_of_codeShift_ne`). If they agree at some γₖ there, or a finite list of γₖ excludes agreement, the patterns are the same (`GeminiRecoverSubThresholdDominance`). More pairs: `GeminiRecoverAppCompAdjunction`. On three or more points (w·w)·w is covered by no family beyond the tables.',
   'Two words on two points: the question is whether the two maps agree somewhere from the larger critical point on (`two_invariant_pair_iff_coinc`, for words that differ in critical point or at some γₖ) [Lean, by Gemini, checked N:integrate-gemini-8, 10, 11]. Settled are words of equal shift with such a difference, which always agree somewhere (`two_invariant_of_codeShift_eq`), and words of different shift for which finitely many γₖ show that the maps agree somewhere or nowhere (`GeminiRecoverSubThresholdDominance`); the shift is 1 for the letter, that of b for a·b, the sum for a∘b. Left are words of equal shift and equal critical point that no γₖ is known to tell apart, and words of different shift that the γₖ below a computed bound do not decide; many families of pairs are proved to be settled (N:integrate-gemini-11, sections 1 and 2).'),
  (BL, 'Nothing from this session. The case n ≤ 5 rests on',
   f'Many more pairs since then ({N}); the description of what is left is the same. Nothing from this session. The case n ≤ 5 rests on')]
T['many'] = [
  (OT, ', or composed from w and w·w (`multi_invariant_selfAppSemigroup`), and for words',
   f', or composed from w, w·w, w·(w·w), … (`multi_invariant_towerMonoid`, checked {N}), and for words'),
  (RM, 'whose words are all composed from one word w and w·w (`multi_invariant_selfAppSemigroup`) [Lean, by Gemini, second reader N:integrate-gemini-8]',
   f'whose words are all composed from w, w·w, w·(w·w), … for one word w (`multi_invariant_towerMonoid`) [Lean, by Gemini, checked {N}]'),
  (RD, 'when they are composed from w and w·w (`multi_invariant_selfAppSemigroup`),',
   f'when they are composed from w, w·w, w·(w·w), … (`multi_invariant_towerMonoid`, checked {N}),'),
  (BL, 'Later on 25 Dec more pairs of words on two points (N:integrate-gemini-10), nothing new for n ≥ 7.',
   f'Later on 25 Dec more pairs of words on two points (N:integrate-gemini-10, {N}), and for any finite number of points all words composed from w, w·w, w·(w·w), … (`GeminiRecoverTowerMonoidMulti`, {N}); nothing new for n ≥ 7.'),
  (BR, 'For two points and two words there is more, by the shift of the words: N:integrate-gemini-10, section 2.',
   f'For two points and two words there is more, by the shift of the words, and for any number of points all words composed from w, w·w, w·(w·w), … are settled: N:integrate-gemini-10, section 2; {N}, section 1.')]
LOGTEXT = f"""**integrate-gemini-11** (25 December 2026, Claude, Opus 5.6) [Lean, by Gemini]. Eleven modules on RECOVER checked against their memos, built and filed (`GeminiRecover` with `TowerMonoidMulti`, `PassiveLowerLift`, `RightCompCoinc`, `RightCompCoincPairs`, `LeftCompDichotomy`, `CommutatorSep`, `StabCommutator`, `RightAppSep`, `LeftPowCompBounds`, `AppCompDominance`, `PrefixListAdjunction`). New for any finite number of points: all words composed from w, w·w, w·(w·w), … (`multi_invariant_towerMonoid`). For two points and two words many more pairs, but what is left has the same description: pairs that no critical point γₖ is known to decide. The tables for n ≥ 7 are unchanged, RECOVER stays open. Five headers said too much and were corrected in the filed copies."""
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
