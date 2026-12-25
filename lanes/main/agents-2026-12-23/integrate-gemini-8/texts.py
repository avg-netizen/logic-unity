#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-8 (RECOVER).
texts.py [key...]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [key...]   : prints old and new texts
texts.py --apply [key...]  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
PG, BL, MO = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/cross-root/MODULES.md'
N = 'N:integrate-gemini-8'
C = f'**Checked 25 December, {N}: '
T = {}

T['pg'] = [
(PG, "All other patterns on three or more points stay open, and so does n ≥ 6 |\n",
 "All other patterns on three or more points stay open, and so does n ≥ 6 (n = 6: see the next row) |\n"
 f"| 12, 24, part | `GeminiRecoverAtlasSix` | all movers have the same tables for n = 6, 21 of them. {C}holds as stated, no hypotheses on the movers, filed.** One side statement (`two_invariant_below_gamma_six`) assumes total F, which the memo does not say. Open from n = 7 on |\n"
 f"| 12, part | `GeminiRecoverLowerBand`, `…UpperBandParity`, `…ThirdBand`, `…ThirdBandEven`, `…MuBandSeven`, `…R5BandSeven`, `…R6BandSeven`, `…BandThreeSeven`, `…MuBandEight`, `…R5BandEight`, `…BarrierBand`, `…FifthBandNine` | equal tables on parts of the points: for every n on [0, μ) and from γ(n−2) on; for n = 7 everywhere but on [γ(3), μ₄); for n = 8 everywhere but on [σ, γ(4)); for n = 9 on [0, μ) and from γ(4) on. {C}hold as stated, filed.** No further n is settled as a whole |\n"
 f"| 12, part | `GeminiRecoverScalingEmbedTwo`, `…ScalingEmbedLift` | when multiplication by 2^r maps the Laver table A_m into A_(m+r). {C}hold as stated, filed.** Finite tables only, nothing on movers but `num_mul_agree_…` |\n"
 f"| 12, part | `GeminiRecoverBandSeparatedPowers`, `…SelfAppSemigroup` | any finite number of points: the same patterns for all movers if the words are powers of one word, or composed from w and w·w, or keep to separate bands. {C}hold as stated, filed** |\n"
 f"| 24, part | `GeminiRecoverTowerMonoid`, `…CompCoinc`, `…AppCompTowerCoinc`, `…AppPrefixCancel`, `…AppCoinc`, `…TwoCodeSingleEdge` | two points: the same patterns for all words composed from w, w·w, w·(w·w), …; for certain pairs of words; for a pair in general reduced to one question. {C}hold as stated, filed.** `…AppPrefixCancel` holds for any number of points |\n"),
(PG, "| 3216 lines, does not compile (more than 100 errors, the first in line 1272: recursion depth) |\n",
     f"| 3216 lines, does not compile (more than 100 errors, the first in line 1272: recursion depth). No longer needed: `GeminiRecoverAtlasSix` proves the statement ({N}) |\n"
     f"| 12 | `GeminiRecoverR6BandEight.lean`, `…ScalingEmbedFour.lean`, `…ScalingEmbedFive.lean`, `…BandThreeFourSeven.lean`, `…ThirdBandModFour.lean` | the band [σ, γ(3)) for n = 8; scaling by 16; scaling of A_5; the missing band for n = 7; the third band for n = 4k+3 | the first two unfinished by their own memos, the others with open claims and no memo (the one for n = 7 does not compile); not filed, not counted as proved ({N}) |\n"),
]
T['ot'] = [
(OT, "these are equal for n ≤ 5, and n ≥ 6 is left (`two_recover_iff_from_six`; all by Gemini, checked N:integrate-gemini-3, for n ≤ 5 also N:clean-up-4) |",
     f"these are equal for n ≤ 6, and n ≥ 7 is left (`two_recover_iff_from_seven`; all by Gemini, checked N:integrate-gemini-3, {N}). Also settled, for all words w and u: patterns whose words are composed from w, w·w, w·(w·w), … (`two_invariant_towerMonoid`), and the pairs w and w∘u, w and u∘w, w·u and w∘u, w and w·(w∘u), w and w·(u∘w). For two words with different critical points all patterns are the same for both movers if and only if both movers, or neither, have a point from the larger critical point on where the two words agree (`two_invariant_pair_iff_coinc`; Gemini, checked {N}) |"),
(OT, "(`fin_invariant_singleton`; both Gemini, checked N:integrate-gemini-7). In general **open**; the same patterns on three points would give the same on two (`two_recover_of_three_recover`) |",
     f"(`fin_invariant_singleton`; both Gemini, checked N:integrate-gemini-7). Also for every set of words that are powers of one word under composition (`fin_invariant_comp_powers_cor`), or composed from w and w·w (`multi_invariant_selfAppSemigroup`), and for words that keep to separate bands (`fin_invariant_band_separated_powers`). Writing the same word u in front, w ↦ u·w, does not change the question (`recover_image_app_iff`; all Gemini, checked {N}). In general **open**; it is equivalent to equal tables `Atlas` for every n, equal for n ≤ 6, open from n = 7 on (`recover_iff_from_seven`) |\n"
     f"| the tables `Atlas` for n ≥ 7, by position of the point | equal for every n below μ and from γ(n−2) on (`lowerBandAtlas_eq`, `upperBandAtlas_eq_unconditional`). Left: for n = 7 the points in [γ(3), μ₄); for n = 8 those in [σ, γ(4)); for n = 9 those in [μ, γ(4)); for n ≥ 10 those in [μ, γ(n−2)). Here μ is the least upper bound of the z(y) with y < γ(1), σ that of the z(y) with y < μ, μ₄ is μ formed for the fourth left power of z; γ(1) < μ < γ(2) < σ < γ(3) < μ₄ < γ(4) (Gemini, checked {N}) |"),
]
T['rm'] = [
(RM, "| Two points from n = 6 on; three or more points. Blocked rows 12, 24. |", "| Two points and more, from n = 7 on. Blocked rows 12, 24. |"),
(RM, "On finitely many points they agree for patterns with one word and for patterns in which no word sends one point to another (`fin_invariant_singleton`, `fin_invariant_of_no_edge`) [Lean, by Gemini, second reader N:integrate-gemini-7]; on two points the rest is equivalent to equal finite tables for all n, true for n ≤ 5 (`two_recover_iff_from_six`) [Lean, by Gemini, second reader N:integrate-gemini-3]. |",
     f"On finitely many points they agree for patterns in which no word sends one point to another (`fin_invariant_of_no_edge`) [Lean, by Gemini, second reader N:integrate-gemini-7] and for patterns whose words are all composed from one word w and w·w (`multi_invariant_selfAppSemigroup`) [Lean, by Gemini, second reader {N}]; the rest is equivalent to equal finite tables for all n, true for n ≤ 6 (`recover_iff_from_seven`) [Lean, by Gemini, second reader {N}]. |"),
]
T['rd'] = [
(RD, "(`two_recover_of_three_recover`). Everything else on three or more points is open.\n",
     "(`two_recover_of_three_recover`).\n\n"
     f"**The tables from n = 6 on [Lean, by Gemini, second reader {N}]:** any two movers, at any two limit ranks, have the same 21 tables for n = 6 (`atlas_six_eq`), so all patterns are settled if the tables agree for n ≥ 7 (`recover_iff_from_seven`), and arbitrarily large n are enough (`recover_iff_arbitrarily_high`). For every n the tables agree for the points below μ (`lowerBandAtlas_eq`) and from γ(n−2) on (`upperBandAtlas_eq_unconditional`). For n = 7 only the points in [γ(3), μ₄) are left, for n = 8 those in [σ, γ(4)), for n = 9 those in [μ, γ(4)) (`GeminiRecover{{MuBand,R5Band,R6Band,Band3}}Seven`, `…ThirdBand`, `…{{MuBand,R5Band}}Eight`, `…BarrierBand`, `…FifthBandNine`; μ is the least upper bound of the z(y), y < γ(1), σ that of the z(y), y < μ, μ₄ is μ for the fourth left power). A reduction for all n carries the points from γ(m) on over to a smaller table (`scaledBandAtlas_eq_of_atlas_eq`), under two conditions on finite tables; one of them says the same as that multiplication by 2^r maps the Laver table A_(n+1−r) into A_(n+1) [hand], and this fails for r = 2 from n = 6 on and for odd r from n = r+2 on (`scalingEmbed_two_iff_le_four`, `scalingEmbed_odd_iff_le_two`). It says nothing on the points below γ(r). So the bands do not add up to a proof for all n.\n\n"
     f"**Families of words [Lean, by Gemini, second reader {N}]:** on any finite number of points all movers show the same patterns when the words are powers of one word under composition (`fin_invariant_comp_powers_cor`), when they are composed from w and w·w (`multi_invariant_selfAppSemigroup`), and when each word that sends a point to another does so only below the critical points of the higher words, and words with its critical point are powers of a common one (`fin_invariant_band_separated_powers`). On two points: words composed from w, w·w, w·(w·w), … (`two_invariant_towerMonoid`), and several kinds of pairs (`GeminiRecover{{CompCoinc,AppCompTowerCoinc,AppPrefixCancel,AppCoinc}}`). For two words with different critical points the question is whether the two maps agree somewhere from the larger critical point on (`two_invariant_pair_iff_coinc`). Words such as (w·w)·w are covered by none of these beyond the tables.\n"),
(RD, "(on two points: from n = 6 on, see above)", "(from n = 7 on, see above)"),
]
T['bl'] = [
(BL, "Brief for another model: `agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md` (25 Dec) |",
     f"Brief for another model: `agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md` (25 Dec). Gemini, 25 Dec: equal tables for n = 6 (`GeminiRecoverAtlasSix`); for n = 7, 8, 9 on parts of the points; several families of words on any number of points; checked and filed, {N}. Open: n ≥ 7 |"),
(BL, "the rest is equivalent to a statement on finite tables, true for n ≤ 5, open from n = 6 on.",
     f"the rest is equivalent to a statement on finite tables, true for n ≤ 5, since 25 Dec also for n = 6 (`GeminiRecoverAtlasSix`, {N}), open from n = 7 on."),
]
def mod(m, t): return f"- **`GeminiRecover{m}`** RECOVER: {t} *(row 12, {N})*\n"
two = "- **`GeminiRecoverTwoPoints`** RECOVER: two points"
T['mo'] = [
(MO, two,
 mod('AppCoinc','two points: when a·b and a agree at a point, and the words wᵐ and wᵐ·wᵏ. `two_invariant_compPow_app_compPow`')
 +mod('AppCompTowerCoinc','two points: where a·b and a∘b agree, and pairs of words of this kind. `two_invariant_pair_app_comp`')
 +mod('AppPrefixCancel','any finite number of points: a common word in front does not change the question. `recover_image_app_iff`')
 +mod('AtlasSix','equal tables for n = 6. `atlas_six_eq`, `recover_iff_from_seven`')
 +mod('BandSeparatedPowers','any finite number of points: powers of words in separate bands. `fin_invariant_band_separated_powers`')
 +mod('BandThreeSeven','n = 7, points in [μ₄, γ(4)). `upperBand3Atlas_seven_eq`')
 +mod('BarrierBand','n = 8, points from γ(4) on. `bandAtlas_eight_four_eq`')
 +mod('CompCoinc','two points and two words: the exact remaining question. `two_invariant_pair_iff_coinc`')
 +mod('FifthBandNine','n = 9, points from γ(4) on; the reduction to smaller tables. `fifthBandAtlas_nine_eq`, `scaledBandAtlas_eq_of_atlas_eq`')
 +mod('LowerBand','every n, points below μ. `lowerBandAtlas_eq`')
 +mod('MuBandEight','n = 8, points in [μ, γ(2)). `r4BandAtlas_eight_eq`')
 +mod('MuBandSeven','n = 7, points in [μ, γ(2)). `r4BandAtlas_seven_eq`')
 +mod('R5BandEight','n = 8, points in [γ(2), σ). `r5BandAtlas_eight_eq`')
 +mod('R5BandSeven','n = 7, points in [γ(2), σ). `r5BandAtlas_seven_eq`')
 +mod('R6BandSeven','n = 7, points in [σ, γ(3)). `r6BandAtlas_seven_eq`')
 +mod('ScalingEmbedLift','Laver tables: from A_m to A_(m+1) for multiplication by 2^r. `scalingEmbed_succ_iff_eighth`')
 +mod('ScalingEmbedTwo','Laver tables: multiplication by 4 maps A_m into A_(m+2) exactly for m ≤ 4, by odd powers of 2 only for m ≤ 2. `scalingEmbed_two_iff_le_four`')
 +mod('SelfAppSemigroup','any finite number of points: words composed from w and w·w. `multi_invariant_selfAppSemigroup`')
 +mod('ThirdBand','n = 7, points from γ(4) on. `thirdBandAtlas_seven_eq`')
 +mod('ThirdBandEven','even n: which rows are live at 2^(n−3). `live_at_sub_three_even_subset`')
 +mod('TowerMonoid','two points: words composed from w, w·w, w·(w·w), …. `two_invariant_towerMonoid`')
 +mod('TwoCodeSingleEdge','two points, two words: patterns in which no pair of points is joined by both words. `two_invariant_two_codes_single_edge`')
 +mod('UpperBandParity','every n ≥ 4, points from γ(n−2) on. `upperBandAtlas_eq_unconditional`')
 +two),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; sh = '--show' in a
    ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'== {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
