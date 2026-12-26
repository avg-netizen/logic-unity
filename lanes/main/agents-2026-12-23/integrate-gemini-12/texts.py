#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-12.
texts.py [keys]          : checks that every old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new texts
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD, BL = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md', 'lanes/main/BLOCKED-OPUS56.md'
BR = 'lanes/main/agents-2026-12-23/handover-11-12/ROW-12-RECOVER.md'
PO = 'lanes/main/agents-2026-12-23/pattern-order/NOTE.md'
MO = 'lanes/main/cross-root/MODULES.md'
N = 'N:integrate-gemini-12'
T = {}
T['recover'] = [
  (OT, 'For two words (Gemini, checked N:integrate-gemini-8, 10, 11): **settled** are', 'For two words (Gemini, checked N:integrate-gemini-8, 10, 11, 12): **settled** are'),
  (OT, 'many families of pairs are proved to be of these kinds. **Left** are', 'many families of pairs are proved to be of these kinds, among them w with every word made from w by application alone (`two_invariant_pair_pureApp`). **Left** are'),
  (OT, '(`multi_invariant_towerMonoid`, checked N:integrate-gemini-11), and for words that keep to separate bands',
   f'(`multi_invariant_towerMonoid`, checked N:integrate-gemini-11), or a union of finitely many blocks of this kind, all but the last finite, for words w₁, w₂, … with separate critical points, if no word of a block sends a point of the pattern up to one that the next wᵢ moves (`multi_invariant_towerMonoid_chain`, checked {N}), and for words that keep to separate bands'),
  (RD, '[Lean, by Gemini, checked N:integrate-gemini-8, 10, 11]. Settled are', '[Lean, by Gemini, checked N:integrate-gemini-8, 10, 11, 12]. Settled are'),
  (RD, 'many families of pairs are proved to be settled (N:integrate-gemini-11, sections 1 and 2).',
   f'many families of pairs are proved to be settled, among them w with every word made from w by application alone (`two_invariant_pair_pureApp`) (N:integrate-gemini-11, sections 1 and 2; {N}, section 3).'),
  (BL, '(`GeminiRecoverTowerMonoidMulti`, N:integrate-gemini-11); nothing new for n ≥ 7.',
   f'(`GeminiRecoverTowerMonoidMulti`, N:integrate-gemini-11), also several finite blocks of such words under a condition on the pattern (`GeminiRecoverActiveLowerLift`, {N}); nothing new for n ≥ 7.'),
  (BL, 'Many more pairs since then (N:integrate-gemini-11); the description', f'Many more pairs since then (N:integrate-gemini-11, {N}); the description'),
  (BR, 'N:integrate-gemini-10, section 2; N:integrate-gemini-11, section 1.', f'N:integrate-gemini-10, section 2; N:integrate-gemini-11, section 1; {N}, section 3.')]
T['row35'] = [
  (RD, 'One new rule is proved sound (`limit_source_reflection_tower`, same); whether it is enough is open.',
   f'One new rule is proved sound (`limit_source_reflection_tower`, same). Whether it is enough is open; for N = 3 there is a pair with equal values that would show that it is not, if one derivation is proved impossible (`GeminiPatOrdLSRIncomplete`, by Gemini, {N}).'),
  (BL, 'whether they are complete with the new rule of these modules (`limit_source_reflection_tower`), and so the comparison of patterns of order 3 by rules.',
   f'whether they are complete with the new rule of these modules (`limit_source_reflection_tower`), and so the comparison of patterns of order 3 by rules. For N = 3 Gemini has a candidate against it: a pair P\\*, B\\* with equal values and P\\* ⊢ B\\* [Lean]; the missing step is that B\\* ⊢ P\\* fails (`GeminiPatOrdLSRIncomplete`, filed, {N}, section 1). The same file proves a more general law (`limit_source_reflection_param`), which could be the next rule. For N ≥ 4 there is nothing on this yet.'),
  (PO, '- **Open:** whether the rules with the new one are complete, for N = 3 or any N ≥ 3.',
   f'- **Open:** whether the rules with the new one are complete, for N = 3 or any N ≥ 3. (Later on 25 December: for N = 3 a pair with equal values, P\\* with 7 and B\\* with 4 points, P\\* ⊢ B\\*; if B\\* ⊢ P\\* fails, which is not proved, the rules are incomplete also with the new one; {N}, section 1.)')]
T['seed'] = [
  (BL, '(nine modules `GeminiMixedReturns*`); neither decides a place of the seed.',
   f'(nine modules `GeminiMixedReturns*`); the order of three named upper bounds, j₍₁₁₎(4) < j₍₁₃₎(256) < j₍₁₄₎(256) (`GeminiSeedJ11J13Order`, {N}); none of these decides a place of the seed.')]
NEW = [
 "**`RoadOrderThreePlain*`** (4 modules, ours) Order 3 stated from mathlib alone: the hard walls of pure R₃ below the core bound are the values, with addition not; gaps of the core; the enumeration and the law of the walls. `RoadOrderThreePlainProof.orderThree` *(N:order-three-plain)*",
 "**`RoadStrengthPlain*`** (3 modules, ours) The standard matrices with at most n+1 rows have order type at most that of the core of Rₙ⁺, n ≥ 1, from definitions on top of mathlib. `RoadStrengthPlainProof.strength` *(N:strength-plain)*",
 "**`RoadRomega*`** (3 modules, ours) All standard matrices, with any number of rows, have smaller order type than the core of R_ω, with and without addition. `RoadRomegaPlainProof.romega` *(N:romega-z2)*",
 "**`RoadRulesGap`** (ours) For n ≥ 3 no sound rules generate initial segments of the ordinals. Nothing on whether rules decide the order of values. `RoadRulesGap.rules_gap`, `RoadRulesGap.no_generation` *(N:rules-gap)*",
 "**`RoadChainsTwo`** (ours) Chains cover every pattern with addition; for order 2 the core lies below Λ iff there are chains of each finite length below Λ. `RoadChainsTwo.chain_cov`, `RoadChainsTwo.core_two_lt_iff` *(N:chains-two)*",
 "**`RoadWallsAdd*`** (11 modules, ours) Patterns with addition: for orders 2 and 3 minimal coverings add no relation and are unique, isominimal copies exist, and the laws are necessary and sufficient for a pattern to occur; for n ≥ 3 some hard wall below the core bound is no value; for n ≥ 1 the list of the hard walls. `RoadWallsAddThree.minimal_exact_add`, `RoadWallsAddUniqueCore.isoCopy_add`, `RoadWallsAddPatOccurs.occurs_iff`, `RoadWallsAddGap.wall_not_value`, `RoadWallsAddLaw.walls_enumerated`, `RoadWallsAddLaw.law_one` *(N:isominimal-three-add, N:patterns-add-occur, N:walls-add-law)*",
 "**`RoadCompensOne*`** (10 modules, ours) The compensation conjecture for n = 1: the core of R₁⁺ and the core of pure R₂ have the same order type, 1^∞. `RoadCompensOne.compensation_one`, `RoadCompensOne.mu_eq`, `RoadCompensOnePlainProof.compensOne` *(N:compensation-one, N:compensation-one-plain)*",
 "**`RoadFreeExt*`** (13 modules, ours) The free extension of a chain of k points of order 2 by Carlson's generating rules is well-founded. `RoadFreeExtMain.chains` *(N:chains-two-lean)*",
 "**`RoadCoreGen*`** (11 modules, ours) The core of R₂⁺ is the union of initial segments isomorphic to Carlson's generated orders C_k^∞, and a program lists their points. `RoadCoreGenCore.core_generated`, `RoadCoreGenComp.core_type_prog` *(N:core-two-generated)*",
 "**`RoadCoreTwoPlain*`** (7 modules, ours) The same from definitions on top of mathlib; the program is primitive recursive; a short proof that its points are well-ordered. `RoadCoreTwoPlainProof.coreTwo`, `RoadCoreTwoPlainRec.prog_prim`, `RoadCoreTwoPlainCount.points_wf` *(N:core-two-plain, N:count-program)*",
 "**`RoadCarlson{Def, Elem}`** (ours) Carlson's Definition 5.3 (2009), with one word changed: a ≤ₖ b by elementarity implies his relation, k = 1, 2. The converse for k = 2 is not proved here. `RoadCarlsonElem.inf₂_of_row`, `RoadCarlsonElem.hyp_of_presents` *(N:carlson-variant)*",
 "**`RoadTwo{Term, Std, End}`** (ours) The standard two-row matrices have type κ₂ = 1^∞. `RoadTwoEnd.type_two`, `RoadTwoEnd.first_case_true` *(N:strength-two)*",
 "**`RoadPatMatAdd{Chain, Gen, Mono, One, Sup, Two}, RoadCompens`** (7 modules, ours) The compensation conjecture: its two halves as statements; the lower half for n = 1; for n ≥ 1 a sufficient condition for one half, and that the simpler condition is false. `RoadPatMatAddOne.lower_one`, `RoadPatMatAddTwo.below_H`, `RoadPatMatAddMono.av_not_monotone`, `RoadPatMatAddSup.half_of_chains` *(N:compensation-pure)*",
 "**`RoadStrength, RoadStrengthGap`** (ours) When the pure patterns of order N and the standard matrices with N rows have the same type: a criterion; one gap between matrix values measured for N = 3. `RoadStrength.answer_eq_iff`, `RoadStrengthGap.gap_exact` *(N:strength-three)*",
 "**`RoadRowCrossing, RoadWallsDef, GeminiWallsCrossingGeTwo`** (two ours, one by Gemini) The first relation that a minimal covering adds in pure Rₙ needs a crossing, with s ≥ 2; statements with k blocks of quantifiers below a point. `RoadRowCrossing.crossing_row`, `GeminiWallsCrossingGeTwo.crossing_row_ge_two`, `RoadWallsDef.Sg.transfer` *(N:walls3-cover-row, N:integrate-gemini-10)*",
 f"**`RoadPatOrdNotCN, GeminiPatOrdLSRIncomplete`** (one ours, one by Gemini) Patterns: derivations by D, W, R, T, T⁺ in any order do not decide all pairs, for every N ≥ 3. With the new rule, N = 3: it is sound, and there is a candidate pair; incompleteness is **not** proved, in spite of the name. `RoadPatOrdNotCN.not_CN`, `GeminiPatOrdLSRIncomplete.derivesLSR_sound`, `GeminiPatOrdLSRIncomplete.hasPatCoverTop_PStar_iff_BStar` *(row 35, N:walls3-cover-row, {N})*",
 "**`RoadEmptyHypotheses`** (ours) Two of our records of hypotheses are contradictory, so the theorems with them say nothing as they stand. `RoadEmptyHypotheses.sec5_empty`, `RoadEmptyHypotheses.thm44_empty` *(N:empty-hypotheses)*",
 f"**`GeminiRecover{{TowerMonoidMulti, PassiveLowerLift, ActiveLowerLift}}`** RECOVER, any finite number of points: words composed from w, w·w, w·(w·w), …, and unions of sets of words with separate critical points under conditions. `GeminiRecoverTowerMonoidMulti.multi_invariant_towerMonoid`, `GeminiRecoverActiveLowerLift.multi_invariant_towerMonoid_chain` *(row 12, N:integrate-gemini-11, {N})*",
 f"**`GeminiRecover{{KappaShiftCoinc, UnequalShiftDominance, SubThresholdDominance, AppCompAdjunction, PureAppPair, RightCompCoinc, RightCompCoincPairs, RightCompSep, LeftCompDichotomy, CommutatorSep, StabCommutator, RightAppSep, LeftPowCompBounds, AppCompDominance, AppCompFullDichotomy, ZeroBitCoinc, PrefixListAdjunction}}`** (17 modules) RECOVER, two points and two words, by the shift of the words; the first three have the general statements, the others families of pairs. `GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq`, `GeminiRecoverPureAppPair.two_invariant_pair_pureApp` *(rows 12, 24, N:integrate-gemini-10, -11, -12)*",
 f"**`GeminiTrackAInvPullback, GeminiSeedJ11J13Order`** Track A: more words that are not in `Inv i`; Mixed: the order of named upper bounds for the seed. `GeminiTrackAInvPullback.not_mem_inv_0_of_eval6_pullback`, `GeminiSeedJ11J13Order.named_order_chain` *(rows 20 and 11; N:integrate-gemini-9, {N})*",
]
T['modules'] = [
  (MO, '### 5.12 Groups filed on 25 December (11)', f'### 5.12 Groups filed on 25 December ({11 + len(NEW)})'),
  (MO, 'One line per group; the modules `Road*` among them stand singly above as well.', 'One line per group; some of the modules `Road*` among them stand singly above as well. Modules `Gemini*` are by Gemini, statements checked by one of our sessions.'),
  (MO, 'The converse for n = 3 is open. `RoadWalls3FirstRoofValue', 'The converse for n = 3 is proved in the other modules `RoadWalls3*` (16): in pure R₃ every hard wall below the core bound is a value, minimal coverings are unique and add no relation, every pattern of order 3 occurs. `RoadWalls3CoverExact.walls3`, `RoadWalls3Unique.min_unique`, `RoadWalls3Patterns.pattern_occurs`, `RoadWalls3FirstRoofValue'),
  (MO, '\n\n### 5.13 Provisional and left out', ''.join('\n- ' + x for x in NEW) + '\n\n### 5.13 Provisional and left out')]
LOGTEXT = f"""**integrate-gemini-12** (25 December 2026, Claude, Opus 5.6) [Lean, by Gemini]. Seven modules checked against their memos, built and filed. Row 35: the rules with limit source reflection are **not** shown incomplete, in spite of the name `GeminiPatOrdLSRIncomplete`; for N = 3 there is a candidate pair with equal values, and one underivability is missing; the rule and a more general law are proved sound; nothing on row 33. Seed of MIXED-MINIMA: the order of three named upper bounds (`GeminiSeedJ11J13Order`), no place decided. RECOVER: w with every word made from w by application alone on two points, more pairs, and finite blocks of words on any finite number of points under a condition; what is left for two words has the same description, the tables for n ≥ 7 are unchanged. Not filed: `GeminiRecoverScalingEmbedFourExact` (no memo, unfinished). MODULES.md, section 5.12: {len(NEW)} groups added. Row 35 and RECOVER stay open."""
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
