#!/usr/bin/env python3
"""Old and new page texts of integrate-gemini-9.
texts.py [key...]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [key...]   : prints old and new texts
texts.py --apply [key...]  : writes the pages. For the main thread only."""
import sys, pathlib, re
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
PO = 'lanes/main/agents-2026-12-23/pattern-order/NOTE.md'
N = 'N:integrate-gemini-9'
C = f'**Checked 25 December, {N}: '
T = {}

# ---------- pattern-order ----------
T['po'] = [
(PO, "For N = 3 **no, not with these rules**: for one pair with 5 and 3 points\nthey prove e(A) ≤ e(P), and neither e(A) < e(P) nor equality can be derived (section 8) [hand, on a complete check by program]. So conjecture C₃ is refuted as stated. Which of the two is true is open; the order of the values\nitself, and row II-3 for order 3, are not touched by this.",
     f"For every N ≥ 3 **no, not with these rules**: for N = 3 and one pair with 5 and 3 points\nthey prove e(A) ≤ e(P), and neither e(A) < e(P) nor equality can be derived (section 8) [hand, on a complete check by program; now also Lean, by Gemini, {N}]. The values are in fact equal, and for every N ≥ 3 there is such a pair [Lean, by Gemini, {N}; section 9]. So C_N is false for all N ≥ 3. The order of the values\nitself, and row II-3 for order 3, are not touched by this."),
(PO, "## 4. The conjecture (N = 1, 2 proved in section 6; N = 3 refuted for these rules in section 8)",
     "## 4. The conjecture (N = 1, 2 proved in section 6; refuted for these rules for N = 3 in section 8, for all N ≥ 3 in section 9)"),
(PO, "C₃ is false as stated (section 8).", "C_N is false as stated for every N ≥ 3 (sections 8 and 9)."),
(PO, "The pair (A, P) is not decided by this: the example is not shown to be the least covering of P,\nand equality is possible, not proved.",
     f"""The pair (A, P) was not decided by this.

## 9. All N ≥ 3: refuted, and the pairs of section 8 are equal [Lean, by Gemini, statements compared, {N}]

- **The four pairs of section 7 have equal values:** e(P) = e(A) for each, in every presentation, pure or with addition (`GeminiPatOrdPairPA.canonicalValue_three_all_four_pairs`, `hasCoverTop_P1_iff_A1` and so on). So the second case of section 8 holds: p₀ ≤₃ p₁ is false in the least covering of P.
- **None of the four can be decided by D, W, R, T⁺** (`GeminiPatOrdFourPairs.all_four_pairs_undecided_by_DWRT`). This contains the theorem of section 8 and the three pairs that had only a random test. The same file proves (T) and (Re) for the relations after a step, for all N and all sizes (`stepRel_trans`, `stepRel_respect`).
- **For every N ≥ 3** there are patterns Q_N with t+5 and B_N with t+3 points, t = ⌊(N−3)/2⌋, with equal values, Q_N ⊢ B_N, and neither Q_N ⊢ B_N⊕• nor B_N ⊢ Q_N (`GeminiPatOrdRefuteAllCN`: `canonicalValue_QN_eq_BN`, `QN_covers_BN`, `QN_not_strict_BN`, `BN_not_covers_QN`).
- **The new sound rule** (`limit_source_reflection`; for higher rows `limit_source_reflection_tower`): if a₀ ≤ₘ a₁ ≤₁ a₂, m ≥ 3, there is, above any bound below a₀, a point p₀ < a₀ with p₀ ≤₂ a₀, such that a₀ and every d with a₀ ≤₂ d are limits of ≤ₘ-successors of p₀. This is what was missing in P.
- **By hand:** the Lean theorems speak of stages by R and T⁺ and one covering at the end; that D and W can be done last is 6.2(a).
- **Open:** whether the rules with the new one are complete, for N = 3 or any N ≥ 3. So a program that compares the values for N ≥ 3 is not given. H_N (blocked row 33) is neither proved nor refuted; that C_N implies it helps for N ≤ 2 only.
- **The threshold** (`limit_closure_threshold_iff`): a limit β of ≤ₘ-successors δ of a with δ ≤ᵣ β is always a ≤ₘ-successor of a if and only if m ≤ r + 2 (r ≤ m, m ≥ 2; r = 0 means no condition). So for ≤₃ the condition δ ≤₁ β is enough, as guessed above, and for ≤₄ it is not."""),
]
T['rows3335'] = [
(BL, "The neighbouring conjecture C_N (`pattern-order`, begun earlier by another agent, no stop) implies it: C₁ and C₂ are finished there as ordered before; C₃ and H_N are not taken up unless the user says so |",
     f"The neighbouring conjecture C_N (`pattern-order`, begun earlier by another agent, no stop) implies it: C₁ and C₂ are finished there as ordered before. **C_N is false for every N ≥ 3** (`GeminiPatOrdRefuteAllCN`, checked and filed, {N}), so for N ≥ 3 this way to H_N is closed; H_N itself is neither proved nor refuted, and is not taken up unless the user says so |"),
(BL, "**Still open:** the comparison of patterns of order 3 by rules, and the pair (A, P) of `agents-2026-12-23/pattern-order/NOTE.md`, section 8 (e(A) < e(P) or e(A) = e(P)).",
     f"The pair (A, P) of `agents-2026-12-23/pattern-order/NOTE.md`, section 8, is decided: e(A) = e(P), and the same for the other three open pairs (`GeminiPatOrdPairPA`). The rules known before are incomplete for every order N ≥ 3 (`GeminiPatOrdRefuteAllCN`; all checked and filed, {N}). **Still open:** whether they are complete with the new rule of these modules (`limit_source_reflection_tower`), and so the comparison of patterns of order 3 by rules."),
]
T['rd-pat'] = [
(RD, "for N = 3 the same rules leave some pairs undecided whatever the number of points (section 8 there) [hand], so a further rule or another method is needed to make the comparison of values computable.",
     f"for every N ≥ 3 the same rules leave some pair undecided whatever the number of points, although its two values are equal (`GeminiPatOrdRefuteAllCN.canonicalValue_QN_eq_BN`, `QN_not_strict_BN`, `BN_not_covers_QN` [Lean, by Gemini, statements compared, {N}; one step by hand, sections 6.2 and 9 there]), so a further rule or another method is needed to make the comparison of values computable. One new rule is proved sound (`limit_source_reflection_tower`, same); whether it is enough is open."),
(RD, "The first candidate for such a rule is no law:", "An earlier candidate for such a rule is no law:"),
]

# ---------- PROVISIONAL-GEMINI ----------
last35 = "Shown is only that the law fails at the points themselves. The pair (A, P) and the comparison for order 3 stay open |\n"
T['pg'] = [
(PG, last35, last35 +
 f"| 33, 35, part | `GeminiPatOrdFourPairs`, `GeminiPatOrdPairPA`, `GeminiPatOrdHigherLSR`, `GeminiPatOrdRefuteAllCN`, `GeminiPatOrdLimitClosureThreshold` | the four open pairs of order 3 have equal values, and the rules D, W, R, T⁺ decide none of them; such a pair exists for every order N ≥ 3, so C_N is false there; a new sound rule; limits of ≤ₘ-successors δ with δ ≤ᵣ β are ≤ₘ-successors exactly for m ≤ r+2. {C}hold as stated, filed.** Our reading of the rules in the files agrees with N:pattern-order; that D and W can be done last is by hand there. H_N and the comparison of patterns of order 3 stay open |\n"
 f"| 2, 8, 27 | `GeminiWitnessForwardD4ThirtyTwo`, `GeminiWitnessForwardD4Tower2059` | for d = 4 the triple does not exist, and (F) holds under total F, if n ≤ 32 or q + n < 2^2059; so for every n if q < 2^2058. {C}hold as stated, filed.** For n ≥ 33 with larger q + n, and for d = 8, n ≥ 65 and d ≥ 16, open |\n"
 f"| 7 | `GeminiCrossRootD3ExactRank` | the pointer in the counterexample D₃ is the known tape `Floor.F`; it has a rank, the same as `gainLimit` (ν, the supremum of the numbers `gain`). {C}holds as stated, without hypotheses, filed.** For which bodies the law holds stays open |\n"
 f"| 15 | `GeminiCrossRootThirdCallFifteen` | the exact bound for one call also for L = 15, so for all L ≥ 14. {C}holds as stated, filed.** Its claim file still says CLAIMED; the memo is finished. L ≤ 13 and two or more calls: open |\n"
 f"| 17 | `GeminiCrossRootCmpCTabU` | with the table `tabU` the program `cmpC` answers exactly on the pairs where both tapes have a name; so every pair of a term and a name is compared; on the tape `badC` it is silent. {C}holds as stated, filed.** For the table `tabS` name against term is open, and so are `NamesC` and `NamesA` |\n"
 f"| 18 | `GeminiCrossRootCovECovADisagree` | on `OrdA` the two orders differ: for tapes with 7 and 9 rows `covA` says yes and `covE` no. {C}holds as stated, without hypotheses, filed.** Its claim file still says CLAIMED; the memo is finished. Whether a yes of `covE` gives one of `covA` is open |\n"
 f"| 32, part | `GeminiCrossRootOneCopyTriple` | the ranks with 0, 1 and 2 copies do not fix the rank of a limit tape: two tapes with 7 rows, ranks ε₀ and ω^(ω^(ω^ω)). {C}holds as stated, without hypotheses, filed.** This refutes the conjecture of N:one-copy. The memo builds on `GeminiCrossRootOneCopy`, which does not compile; the new file does not use it |\n"
 f"| 20, 28 | `GeminiTrackAInvBandExclusion` | a word in `Inv i` moves no number to a new place from κᵢ on and below κᵢ₊₁. {C}holds as stated, without hypotheses, filed.** (0, 7) and `Limit.Exact` stay open |\n"
 f"| 22 | `GeminiMeasTermCalculus` | one theorem for any finite list F of functions κⁿ → κ in L_δ[V], for patterns in which every point is named by a term: occurrence, least copies, comparison, recovery; what the calculus sees of V is the comparison of terms almost everywhere. For patterns without this condition least copies can fail, already with one function of one variable. {C}holds as stated, filed.** Nothing on programs. So row 22 is answered in part |\n"
 f"| 11, part | `GeminiMixedSeedUpperJ13J14` | under total F the sixth number v of the seed is at most two named numbers, and there is a named chart with ten entries. {C}holds as stated, filed.** Whether v equals one of them, and whether there is a least chart, is open |\n"
 f"| 11, 30, part | `GeminiMixedReturns{{Barrier,65536,TwoBarrier,FourFar,FullBandFar,ThreeLtTower,FourLtTower,FiveToFifteen,256Lt16}}`, `GeminiMixedDescentThreshold`, `GeminiMixedPairWordFourMinima`, `GeminiMixedTripleCompose`, `GeminiMixedTripleNonMono` | the relation `Returns y r` below 2^(2^2059): complete lists for r = 1 to 15; for 2 ≤ r < 256 no y between 256 and 2^(2^2059). The way to a negative answer through `Returns` then needs a y of at least this size. A larger second number does not always give a larger third (`triple_not_monotone_in_second`). {C}hold as stated, without hypotheses, filed.** The five questions on the seed (`seed_criterion`) are not touched |\n"),
(PG, "So the conjecture of N:one-copy is **not refuted**.", f"So this file does not refute the conjecture of N:one-copy; `GeminiCrossRootOneCopyTriple` does ({N})."),
(PG, "the end theorem `covE_ne_covA_on_ordA` rests on `sorryAx`. Row 18 stays as it is. N:integrate-gemini-7 |",
     f"the end theorem `covE_ne_covA_on_ordA` rests on `sorryAx`. N:integrate-gemini-7. Proved since then in `GeminiCrossRootCovECovADisagree` ({N}) |"),
(PG, "\nCopies of all unfinished drafts, those of 23 December too, are in `agents-2026-12-23/integrate-gemini-7/not-filed/`.\n",
     f"\nCopies of all unfinished drafts, those of 23 December too, are in `agents-2026-12-23/integrate-gemini-7/not-filed/`.\n\n**Two files of 25 December that are not in `lean/`** (copies in `agents-2026-12-23/integrate-gemini-9/drafts/`, {N}): `GeminiMeasTwoMoversComplete` (row 21, two moving maps with sums; claim still open, no memo, not read, not built); `GeminiTrackAInvPullback` (rows 20, 28: 32 classes of words excluded from `Inv 0`, `Inv 1`, `Inv 2`, among them W 34, 98, 112, 114, 124 from `Inv 0`; memo done, statements compared, but **not verified by us**: our run was stopped at 16 GB).\n"),
]

# ---------- OPEN-TARGETS ----------
T['ot'] = [
(OT, "| raised, d = 4, n < 32 | (F) holds: the triple does not exist (`every_d4_lt_32`, Gemini, checked N:integrate-gemini-7; for n = 16",
     f"| raised, d = 4, n ≤ 32 or q + n < 2^2059; so all n if q < 2^2058 | (F) holds: the triple does not exist (`four_every_through_thirtytwo`, `four_every_lt_tower2059`, Gemini, checked {N}; for n = 16"),
(OT, "the **first open cases of this family** are d = 4, n = 32; d = 8, n = 65; d = 16, n = 64.",
     "the **first open cases of this family** are d = 8, n = 65; d = 16, n = 64; and d = 4, n = 33 only with q + n ≥ 2^2059."),
(OT, "for d = 4 no; for d ≥ 8 open.", "for d = 4 no, if n ≤ 32 or q + n < 2^2059; for d ≥ 8 open."),
(OT, "| 2. a last cut, and S is no positive core. Then S = K is false | Dot, checked N:integrate-dot-1.",
     f"| 2. a last cut, and S is no positive core. Then S = K is false | Dot, checked N:integrate-dot-1 and {N}."),
(OT, "Neither is excluded |",
     f"Neither is excluded. If b is a positive core above a and [a, b, c] is a true row for some c (a *pin* from a to b), one of three things holds (`core_predecessor_wide_barrier`): pins to b come from arbitrarily late points below b; or for a positive core p with a < p < b one y does for all numbers, as in the second case; or there is one finite set H such that every map of H into the points below S that keeps the facts and fixes the points below b moves b downwards or to a point to which b has no pin. If b moves up to such a point t, some true row ends in t that has another point from b on, or that is false with last point b and has a gap longer than ω (`nonpin_core_long_gap`). Not treated: b = a, and b without a pin from a |"),
(OT, "| 6 | then comes v, the least t such that one word of the tables first moves 4, sends 4 to 256 and 256 to t (`gain_six`). v ≥ 2^(2^2059). The exact value is open; no source found asks for it (N:open-value; some older papers were not opened). Named upper bound: v ≤ N with γ_N = j₍₁₃₎(γ₁₆) [source:",
     f"| 6 | then comes v, the least t such that one word of the tables first moves 4, sends 4 to 256 and 256 to t (`gain_six`). v ≥ 2^(2^2059). The exact value is open; no source found asks for it (N:open-value; some older papers were not opened). Named upper bound: v ≤ N with γ_N = j₍₁₃₎(γ₁₆), now in Lean under total F (`greedy_six_bounds`, Gemini, checked {N}) [source:"),
(OT, "then there is no least chart (`no_least_of_smaller`) |",
     f"then there is no least chart (`no_least_of_smaller`). It would be enough that the number to which j₍₁₃₎ sends 256 is smaller than w (`no_least_of_j13_beats_w`, Gemini, checked {N}); not known |"),
(OT, "**Read first.** N:least-six; N:read-4, section 2;",
     f"**One way narrowed.** A least chart is also excluded by a number y ≥ 512, not too large, from which a chain of single steps leads back to 4 (`no_least_of_returns`). Between 256 and 2^(2^2059) there is no y with such a chain back to 4, nor back to any r with 2 ≤ r < 256 (`returns_below_256_far`, Gemini, checked {N}, no hypotheses). Larger y: open.\n\n**Read first.** N:least-six; N:read-4, section 2;"),
(OT, "| (b) a calculus with functions of L_δ[V], so that it says something about V | open |",
     f"| (b) a calculus with functions of L_δ[V], so that it says something about V | for any finite list of functions κⁿ → κ in L_δ[V], and patterns in which every point is named by a term in these functions: occurrence, least copies along well-orders, their comparison, and recovery hold in one theorem each (`GeminiMeasTermCalculus`, Gemini, checked {N}). They depend on V only through the comparison of the terms almost everywhere, and a list with the characteristic function of a set X sees whether X is in V (`charFn_sees_measure`). Without the condition on names, least copies can fail (`ki_unary_swap_no_least_copy`). **Open:** programs, and patterns with points not named by terms |"),
]

# ---------- ROADMAP, DETAILS ----------
T['rm'] = [
(RM, "it holds for d = 4 and n < 32 (`every_d4_lt_32`, by Gemini, second reader N:integrate-gemini-7) and for d = 8 and n ≤ 64 (`eight_every_through_sixtyfour`, by Dot, N:integrate-dot-2); the first open cases are d = 4, n = 32; d = 8, n = 65; d = 16, n = 64 (OPEN-TARGETS, section 2).",
     f"it holds for d = 4 if n ≤ 32 or q + n < 2^2059 (`four_every_through_thirtytwo`, `four_every_lt_tower2059`, by Gemini, second reader {N}) and for d = 8 and n ≤ 64 (`eight_every_through_sixtyfour`, by Dot, N:integrate-dot-2); the first open cases are d = 8, n = 65; d = 16, n = 64 (OPEN-TARGETS, section 2)."),
(RM, "Other elements of the iterates: blocked row 22.", f"Other elements of the iterates: blocked row 22, done for the elements named by terms (`GeminiMeasTermCalculus`, second reader {N}), without programs."),
(RM, "| 10 (new). May the comparison of patterns of order 3 by rules (C₃) go on? It implies the statement of blocked row 33. | yes, C₃ only; at the first stop it goes to another model |",
     f"| 10. May the comparison of patterns of order 3 by rules (C₃) go on? It implied the statement of blocked row 33. | settled: C_N is false for every N ≥ 3 (`GeminiPatOrdRefuteAllCN`, by Gemini, second reader {N}). What is left, completeness with one more rule, belongs to blocked row 35 |"),
]
T['rd'] = [
(RD, "No counterexample. On the tape `middle` it is not decided.",
     f"For d = 4 this also holds for n = 32, and for all n with q + n < 2^2059: no triple, hence every tape passes (`no_fork_d4_lt_36`, `d4_triple_ge_tower2059`, no hypothesis; `four_every_through_thirtytwo`, `four_every_lt_tower2059`, total F) [Lean, by Gemini, second reader {N}]. No counterexample. On the tape `middle` it is not decided."),
(RD, "v ≥ 2^(2^2059), and the exact value is open in the literature [source: Dougherty II §8].",
     f"v ≥ 2^(2^2059), v is at most the number to which j₍₁₃₎ sends 16, and at most the one to which j₍₁₁₎ sends 4 (`greedy_six_bounds` [Lean, total F, by Gemini, second reader {N}]), and the exact value is open in the literature [source: Dougherty II §8]."),
(RD, "it is not if `Limit.Exact` holds. Partial results on `Limit.Exact` under total F",
     f"it is not if `Limit.Exact` holds. A word on which uᵢ and uᵢ₊₁ agree sends no number that it moves to a place between κᵢ and κᵢ₊₁ (`inv_band_exclusion` [Lean, no hypothesis, by Gemini, second reader {N}]). Partial results on `Limit.Exact` under total F"),
]

# ---------- cross-root pages ----------
T['cr'] = [
(EX, "so for L ≥ 14, except L = 15, P has at least (L+16)/3 rows, as in the flat case [`third_one_call_ge_14_ne_15`; by Gemini, `GeminiCrossRootThirdCall{SevenLean,Exact}`, second readers N:integrate-gemini-4, N:integrate-gemini-7].",
     f"so for L ≥ 14 P has at least (L+16)/3 rows, as in the flat case [`third_one_call_ge_14`; by Gemini, `GeminiCrossRootThirdCall{{SevenLean,Exact,Fifteen}}`, second readers N:integrate-gemini-4, N:integrate-gemini-7, {N}]."),
(EX, "whether they agree on all of `OrdA` is not known.",
     f"on all of `OrdA` they do not: for one pair with 7 and 9 rows `covA` says yes and `covE` no [`covE_ne_covA_on_ordA`, by Gemini, second reader {N}]. Whether a yes of `covE` always gives one of `covA` is not known."),
(ST, "`GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_nonisolated_omegaPointer_mul_omega` [Lean, by Gemini, second reader N:integrate-gemini-7];",
     f"`GeminiCrossRootOmegaNonIsolatedGeneral.not_forall_nonisolated_omegaPointer_mul_omega` [Lean, by Gemini, second reader N:integrate-gemini-7]; in this counterexample the pointer has the rank of `gainLimit`, `omegaPointer_D₃_exact_rank` [Lean, by Gemini, second reader {N}];"),
]

# ---------- BLOCKED ----------
def row(n, old, new):
    t = (R/BL).read_text(); m = re.search(rf'^\| {n} \|.*$', t, re.M); l = m[0]
    if l.count(old) != 1: return (BL, f'ROW {n} HAS NOT: {old}', '')
    return (BL, l, l.replace(old, new))
T['bl'] = [
row(7, "Open: for which bodies the law holds, and the rank of the pointer in the counterexample |",
       f"There the pointer has the rank of `gainLimit` (`GeminiCrossRootD3ExactRank`, checked and filed, {N}). Open: for which bodies the law holds |"),
row(8, "(`DotWitnessForkRecordBoundaryEvery`, checked and filed, N:integrate-dot-2); (F) open |",
       f"(`DotWitnessForkRecordBoundaryEvery`, checked and filed, N:integrate-dot-2). The first case now covers n ≤ 32 and all q + n < 2^2059 (`GeminiWitnessForwardD4{{ThirtyTwo,Tower2059}}`, checked and filed, {N}); (F) open |"),
row(11, "Brief for another model:",
        f"25 Dec, Gemini, checked and filed ({N}): named upper bounds for v under total F (`GeminiMixedSeedUpperJ13J14`); the relation `Returns` below 2^(2^2059) (nine modules `GeminiMixedReturns*`); neither decides a place of the seed. Brief for another model:"),
row(15, "For one call the exact bound holds from L = 14 on, except L = 15 (`GeminiCrossRootThirdCallExact`);",
        f"For one call the exact bound holds from L = 14 on (`GeminiCrossRootThirdCallExact`; L = 15: `GeminiCrossRootThirdCallFifteen`, {N});"),
row(17, "name against term for `cmpC` |",
        f"name against term for `cmpC` with the table `tabS`. With the table `tabU` such pairs are all compared (`GeminiCrossRootCmpCTabU`, checked and filed, {N}) |"),
row(18, "Open: such an order on all valid tapes; whether the two agree on all of `OrdA` |",
        f"On all of `OrdA` they do not agree (`GeminiCrossRootCovECovADisagree`, checked and filed, {N}). Open: such an order on all valid tapes |"),
row(20, "(`GeminiTrackAInvObstructions`, checked and filed, N:integrate-gemini-7) |",
        f"(`GeminiTrackAInvObstructions`, checked and filed, N:integrate-gemini-7); where the words in question can send a number: `GeminiTrackAInvBandExclusion` (checked and filed, {N}). Gemini reports 32 more classes of words excluded (`GeminiTrackAInvPullback`); not verified here, it needs more than 16 GB |"),
row(22, "| open. Done before the stop:",
        f"| answered for patterns in which every point is named by a term (`GeminiMeasTermCalculus`, checked and filed, {N}). Open: programs; patterns with other points, where least copies can fail. Done before the stop:"),
row(27, "Open: the triple itself for d ≥ 8; (F) for d = 4, n ≥ 32, for d = 8, n > 64, and for d ≥ 16, n ≥ 4d |",
        f"For d = 4 the triple does not exist and (F) holds if n ≤ 32 or q + n < 2^2059 (`GeminiWitnessForwardD4{{ThirtyTwo,Tower2059}}`, checked and filed, {N}). Open: the triple itself for d ≥ 8; (F) for d = 4, n ≥ 33 with q + n ≥ 2^2059, for d = 8, n > 64, and for d ≥ 16, n ≥ 4d |"),
row(30, "other ways are not excluded.",
        f"other ways are not excluded. The way through `Returns` needs a number of at least 2^(2^2059) (`returns_below_256_far`, checked and filed, {N})."),
row(32, "Not proved, no Lean file.",
        f"This last guess is false in general: the ranks with 0, 1 and 2 copies do not fix the rank of the limit (`GeminiCrossRootOneCopyTriple`, two tapes with 7 rows, checked and filed, {N}); a program may still use the rows."),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; sh = '--show' in a
    ks = [x for x in a if not x.startswith('--')] or list(T)
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:120]))
            else: S[f] = s.replace(o, n)
            if sh: print(f'== {k} {f}\n- {o}\n+ {n}\n')
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
