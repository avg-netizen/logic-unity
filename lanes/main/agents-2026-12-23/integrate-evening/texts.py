#!/usr/bin/env python3
"""Old and new page texts of integrate-evening.
texts.py [keys]          : checks that every old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new texts
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraphs are LOGTEXT1 and LOGTEXT2; --apply does not write them."""
import sys, pathlib
H = pathlib.Path(__file__).resolve().parent; R = H.parents[3]
OT, BL, MO, PG = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/cross-root/MODULES.md', 'lanes/main/PROVISIONAL-GEMINI.md'
RM, RD, WI = 'ROADMAP.md', 'ROADMAP-DETAILS.md', 'lanes/main/full-i1-2026-12-20/WITNESSES.md'
N = 'N:integrate-evening'
old = lambda f: (H/'scratch/old'/f).read_text()
T = {}
T['witnesses'] = [
  (OT, '| 2. WITNESSES (F) | does the standard completion keep a chart minimal? | 2, 8, 27 |',
   '| 2. WITNESSES (F) | settled 25 December: no, under total F the standard completion does not always keep a chart minimal | 2, 8, 27 |'),
  (OT, old('ot2.txt'), f"""**Settled: no, if F is total (25 December 2026).** `Raised.not_universal`: if F is total, `Universal H` is false [Lean, by Codex, `CodexForwardCounter`; statement compared with the question, {N}]. The counterexamples lie in the *raised family* of tapes, with parameters q, d (powers of two) and n, where 2d ≤ n and n + 1 < q. For every power of two d ≥ 16 and every large enough power of two q there are two heights n, n + 1 at which the solver fails, already with one request (`failures`); for larger d there are longer runs of such heights, as long as one likes (`streak`).

* The old chart is even least there, the new tape also has a least chart over it, and the solver's chart is not the least one (`Range.strict_failure`). So what fails is the solver's choice, not the existence of a minimal chart.
* No single counterexample is written down: q must be large and n is defined as a minimum, both without a practical bound. Whether d = 16, n = 64 fails is not known.
* The solver takes the *smallest* number that solves the row. On the raised family the *greatest* one always gives the least chart (`Range.greatest_least`). For other tapes this was not looked at.

The converse direction (R) is false under total F as well: a minimal chart of the completed tape can come from one that is not minimal (`reverse_false`, Codex, A-R2442 to 2444, definitions checked N:witness-read). For *least* charts this cannot happen (`target_least_projects_least`, Dot, proved again in N:witness-read).

**Where (F) does hold,** under total F:

| Case | Source |
|---|---|
| a first family of tapes | A-R2440, 2441, Codex; taken from the notes |
| raised, n < 4d | `Range.four`, Codex |
| raised, d = 4, n < 2^2059, all q; d = 8, n < 8 + 2^2059, all q | `four_every`, `eight_every`, Codex, statements read {N}. They contain the earlier cases by Gemini and Dot (N:integrate-gemini-7, N:integrate-gemini-9, N:integrate-dot-1, N:integrate-dot-2) |
| raised, d ≥ 8, 4d ≤ n ≤ 8d | exactly if one word that makes two given moves in a row does not exist (`Range.window_iff`, Codex, statement read {N}) |

**Left.** (F) as a question is closed. Not decided: on which tapes the solver keeps minimality (for the tape `middle`, for d = 4 and d = 8 with larger n, for d = 16, n = 64); whether one simple rule of choice, such as the greatest number, works for all tapes; whether `Simultaneous` holds, which had been derived only from (F). That *some* choice works is clear, and for a given minimal chart a program finds one corrected list of words that serves all orders of completion (A-R2392); it searches, a rule fixed in advance is not known.

**Read first.** [`codex-2026-12-25/forward/NOTE.md`](codex-2026-12-25/forward/NOTE.md); {N}, section 1.

"""),
  (OT, '`…Window` and `…FirstFork` hold and settle no new case.', '`…Window` and `…FirstFork` hold and settled no new case.'),
  (BL, '(`GeminiWitnessForwardD4{ThirtyTwo,Tower2059}`, checked and filed, N:integrate-gemini-9); (F) open |',
   f'(`GeminiWitnessForwardD4{{ThirtyTwo,Tower2059}}`, checked and filed, N:integrate-gemini-9). **Settled 25 Dec by Codex: (F) is false under total F** (`Raised.not_universal`, `CodexForwardCounter`, checked and filed, {N}) |'),
  (BL, 'Open: the triple itself for d ≥ 8; (F) for d = 4, n ≥ 33 with q + n ≥ 2^2059, for d = 8, n > 64, and for d ≥ 16, n ≥ 4d |',
   f'**(F) settled 25 Dec by Codex: false under total F** ({N}), with failures for every d ≥ 16; for d = 4, n < 2^2059 and d = 8, n < 8 + 2^2059 (F) holds. Open: the triple itself for d ≥ 8, among it d = 16, n = 64 |'),
  (RM, old('rm83.txt'), f'(F) is refuted under `Leveled` (25 December): the solver does not always keep a minimal chart minimal [Lean, by Codex, `Raised.not_universal`, statement compared {N}]. Left: a rule of choice, fixed in advance and without a search, that works on all tapes (OPEN-TARGETS, section 2).'),
  (RD, old('rd440.txt'), f"""- **(F) refuted 25 December [Lean, by Codex, `CodexForwardCounter`; statement compared with the question, {N}].** (F): on a pointwise-minimal input, is the reply of the original deterministic solver pointwise minimal among the feasible replies? Under `Leveled`: not always (`Raised.not_universal`). The failures lie in the raised family with parameters q, d, n: for every power of two d ≥ 16 and every large enough power of two q at two consecutive n (`failures`), and for larger d in arbitrarily long runs (`streak`). The input there is least, and the target has a least chart strictly below the solver's (`Range.strict_failure`). No parameters are written out: n is given by a minimum, q by "large enough". On this family the greatest matching numeral always gives the least target chart (`Range.greatest_least`).
- **Where (F) holds [Lean, total F].** The raised family for n < 4d; for d = 4, n < 2^2059 and d = 8, n < 8 + 2^2059, all q (`four_every`, `eight_every`, by Codex, statements read {N}); for d ≥ 8 and 4d ≤ n ≤ 8d exactly if one triple does not exist (`Range.window_iff`, same). Earlier cases by Gemini and Dot are contained: N:integrate-gemini-7, N:integrate-gemini-9, N:integrate-dot-2. For all tapes (F) is a minimality statement on finite tables (`universal_iff_numeric`, by Dot). On the tape `middle` it is not decided, nor for d = 16, n = 64.
- **Without content since then:** `joint_of_universal`, `simultaneous_of_universal`, `inclusive_of_both`, `Range.required` have the false hypothesis `Universal H`; their docstrings say so. Without it remain `comparisons`, `inclusive_iff`, `Range.one_test` and `Range.criterion`. The conclusion of `Range.required` fails for some parameters; whether `Simultaneous` holds is open.
- **Next deliverable.** A rule of choice for the matching numeral, fixed in advance and without a search, that keeps minimal charts minimal on all tapes, or a tape on which the greatest matching numeral fails. For each minimal chart a program that searches finds a list of words that works (`boundedList`, A-R2392).
- **What it settles.** Unlabelled minima are not carried forward by this solver, and backwards they are not, by the failure of (R): a dominated old chart can be indispensable. So the process with this solver does not give canonical names by minimality alone.
"""),
  (WI, '* **F remains open.** The question is whether the first matching numeral',
   f'* **F remains open.** *(Overtaken on 25 December: F is false under Leveled, `Raised.not_universal`, by Codex; see [its note](../codex-2026-12-25/forward/NOTE.md) and {N}. The rest of this page has the state of 22 December.)* The question is whether the first matching numeral'),
  (PG, 'For n ≥ 33 with larger q + n, and for d = 8, n ≥ 65 and d ≥ 16, open |',
   f'What was open here was taken up by Codex on 25 December: (F) is false for some tapes with d ≥ 16, and holds for d = 4, n < 2^2059 and d = 8, n < 8 + 2^2059 ({N}) |'),
  (MO, '\n\n### 5.13 Provisional and left out',
   f'\n- **`CodexForward*`** (36 modules, by Codex, statements of the end theorems checked by one of ours) WITNESSES (F): under total F the solver does not always keep a minimal chart minimal; on the raised family the greatest matching number does; where the solver is right. `Raised.not_universal`, `Raised.streak`, `Raised.Range.greatest_least`, `Raised.four_every`, `Raised.eight_every` *(rows 2, 8, 27, {N})*\n\n### 5.13 Provisional and left out')]
LOGTEXT1 = f"""**integrate-evening, part 1: WITNESSES (F) is false under total F** (25 December 2026, Claude, Opus 5.6) [Lean, by Codex]. If Laver's F is total, the fixed solver does not always turn a minimal chart into a minimal chart (`Raised.not_universal`, 36 modules `CodexForward*`). The statement is literally the question of OPEN-TARGETS, section 2. The failures lie in the raised family, for every power of two d ≥ 16 and all large q; no parameters are written out. The old chart is least there and the new tape has a least chart, so only the solver's choice of the smallest matching number is wrong; on this family the greatest one is always right. Four of our earlier theorems assumed (F) and now say nothing: their docstrings say so. Open: a rule of choice for all tapes that needs no search. Note: `lanes/main/agents-2026-12-23/integrate-evening/NOTE.md`, section 1."""
EX, ST, SH = 'lanes/main/cross-root/EXPOSITION.md', 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/START-HERE.md'
PO, WD = 'lanes/main/agents-2026-12-23/pattern-order/NOTE.md', 'lanes/main/agents-2026-12-23/zfc-weak-displays/NOTE.md'
CX = f'by Codex, statements checked {N}'
T['crossroot'] = [
  (OT, old('ot5rows.txt'), f"""| `OrdC`, `OrdA`, `OrdB`, `OrdJ`, `OrdE`, `OrdG`, each inside the next | **yes, since 25 December, without hypotheses** (`namesC`, `namesA`, `namesB`, `namesJ`, `namesE`, `namesG`, {CX}). So a program also compares the ranks of any two valid tapes of one of these classes, if they are below H (`comparesC` to `comparesG`). What was missing, a computable list of blocks for all epsilon numbers below H, exists (`fullTable_spec`), and so do the programs for the steps to larger epsilon numbers on names (`jumpP`, `epsP`) |
| `WordClass`, larger: blocks of `OrdG` closed under words, substitution, derivatives and deletion of rows | yes (`WeakWords.names_words`, same) |
"""),
  (OT, '| all valid tapes with a rank below H | **open** (`MainQuestion`). Some lie outside `OrdA`',
   f'| all valid tapes with a rank below H | **open** (`MainQuestion`). It is enough to treat the tapes that are *prime* (no sum or other composite case) and in none of three classes with a program, `WordClass` among them (`WeakWords.main_iff_remaining`, {CX}). Some tapes lie outside `OrdA`'),
  (OT, 'Two weaker questions ask it only for the tapes of a class `OrdC` (`NamesC`) and of a larger class `OrdA` (`NamesA`), both defined',
   'Two weaker questions, settled with yes on 25 December, ask it only for the tapes of a class `OrdC` (`NamesC`) and of a larger class `OrdA` (`NamesA`), both defined'),
  (OT, 'it is known on which pairs it halts (`compare_ranks`, checked N:audit-18); not on all pairs of `OrdC`.',
   'it is known on which pairs it halts (`compare_ranks`, checked N:audit-18); not on all pairs of `OrdC`. For these another program is needed, by names (`comparesC`).'),
  (BL, '| large parts done by later work, also by Opus 5.6 without a stop; CROSS-ROOT open |',
   f'| large parts done by later work, also by Opus 5.6 without a stop. 25 Dec, Codex, checked and filed ({N}): names for all classes up to `OrdG` and beyond (`CodexCrossRootCoverage`); `MainQuestion` open for the remaining prime tapes. Codex goes on (claim of 22:02) |'),
  (BL, 'and with it `NamesA` (`namesA_iff_namesC`) |',
   f'and with it `NamesA` (`namesA_iff_namesC`). **Done 25 Dec by Codex**, checked and filed ({N}): a computable table for all epsilon numbers below H (`fullTable_spec`), so `NamesC` and `NamesA` hold |'),
  (BL, 'Open: from there on and below C (`namesC_of_phiOmPlusOne_gap`) |',
   f'**Done 25 Dec by Codex** for all epsilon numbers below C (`jumpTab`, `startTab`, `fullTable_spec`), checked and filed ({N}) |'),
  (BL, 'Open: any program that compares all pairs, the same question as `NamesC`, `NamesA`; name against term',
   f'A program that compares all pairs of `OrdC` and of `OrdA`: **yes**, by names (`comparesC`, `comparesA`, Codex, 25 Dec, checked and filed, {N}). Open: name against term'),
  (RM, '| All valid tapes below H; the classes `OrdC`, `OrdA`, `OrdB`, `OrdE`. Blocked rows', '| All valid tapes below H. Blocked rows'),
  (RM, old('rm89.txt'), f'*Solved since 25 December* for the classes `OrdC`, `OrdA`, `OrdB`, `OrdJ`, `OrdE`, `OrdG`, without hypotheses (`namesC` to `namesG`), and for a larger class (`names_words`) [Lean, {CX}]; what is left are prime tapes outside these classes (`main_iff_remaining`).'),
  (RD, old('rd453.txt'), f'**Solved 25 December [Lean, {CX}]:** names for every tape of `OrdC`, `OrdA`, `OrdB`, `OrdJ`, `OrdE` and `OrdG` with a rank below H (`CodexCrossRoot.namesC` to `namesG`), without hypotheses, and so a program that compares any two of them (`comparesG`); by a computable table of blocks, with the ε-jump in the cone, for all epsilon numbers below H (`fullTable_spec`). Also for the larger class `WeakWords.WordClass` (`names_words`). `MainQuestion` is left exactly for prime tapes outside this class and two others (`main_iff_remaining`), and holds if a program finds for each of them a tape of `WordClass` with the same rank (`main_iff_stand_in`).\n\n**Also open:** '),
  (RD, 'they run on `NamedC tabS`, so on `OrdK`, and on `NamedC tabTrans` (see CROSS-ROOT)', 'they run on all classes up to `OrdG` and on a larger one (see CROSS-ROOT)'),
  (EX, 'names for it are the same question as for `OrdE` [`ordG_iff`]. No second reader yet.', f'names for it are the same question as for `OrdE` [`ordG_iff`], and since 25 December there is a program for both [`CodexCrossRoot.namesG`, {CX}].'),
  (EX, '| `covA`, `covE` | open: `NamesC` | 11 rows', '| `covA`, `covE` | yes [`namesC`, by Codex] | 11 rows'),
  (EX, '| `covA`, `covE` | open, the same question | 7 rows, rank', '| `covA`, `covE` | yes [`namesA`, by Codex] | 7 rows, rank'),
  (EX, '| `covE` | open, the same question | 8 rows, rank', '| `covE` | yes [`namesB`, by Codex] | 8 rows, rank'),
  (EX, '| `OrdJ` | [`ordJ_test`] | `covE` | open: `NamesC` and one thing more |', '| `OrdJ` | [`ordJ_test`] | `covE` | yes [`namesJ`, by Codex] |'),
  (EX, '| `OrdE` | [`ordE_test`] | `covE` | open: `NamesC` and one thing more |', '| `OrdE` | [`ordE_test`] | `covE` | yes [`namesE`, by Codex] |'),
  (EX, '`NamesC` and `NamesA` ask the same for the tapes of `OrdC` and of `OrdA` only. Where no second reader', f'`NamesC` and `NamesA` ask the same for the tapes of `OrdC` and of `OrdA` only; both hold since 25 December [`namesC`, `namesA`, {CX}]. Where no second reader'),
  (EX, '- **What is left.** Two things; both are open, and together they would answer the main question with yes. The theorems named under 1 are *implications*, but for [`startTab_iff`].', '- **What is left.** Of two things that together would answer the main question with yes, the first is done since 25 December; the second is open.'),
  (EX, old('ex301.txt'), f'  1. *A computable list of blocks with a copy of themselves, for the epsilon numbers in the gap,* that is, from φ(ω,φ(ω,0)) on and below C (φ: see "Epsilon numbers"): **done** [`startTab`, {CX}]. With it come names for all classes up to `OrdG` and programs on names for the steps to larger epsilon numbers [`jumpP`, `epsP`].\n'),
  (EX, 'With 7 rows this leaves 19 of 336 tapes *(computation)*.', f'With 7 rows this leaves 19 of 336 tapes *(computation)*. There is a still larger class with a program for names, `WordClass` [`WeakWords.names_words`, {CX}]; which of the 19 it contains was not looked at. It is enough to find stand-ins in this class for the prime tapes that are left [`main_iff_stand_in`].'),
  (EX, 'For C none is known, nor for the ζ_(i+1) from φ(ω,0) on. Statements: `FixedBelow`; for indices between fixed points `BasesBelow` and `SuccAll`.', f'Since 25 December the same formula is proved for every ζ_(i+1), and the three open statements `FixedBelow`, `BasesBelow` and `SuccAll` hold [`fixedAll`, `fixedBelow`, `basesBelow`, `succAll`, {CX}]. For C none is known.'),
  (ST, old('st56.txt'), f'- `NamesC`, `NamesA` and names for `OrdB`, `OrdJ`, `OrdE`, `OrdG`: **reached 25 December** (`CodexCrossRoot.namesC` to `namesG`, {CX}), by one computable table of blocks for all epsilon numbers below H (`fullTable_spec`). Also for a larger class (`WeakWords.names_words`). Not reached: a program that finds a stand-in for every tape (`WeakWords.main_iff_stand_in`); see "What is left" in section 7 of the exposition.'),
  (SH, old('sh95.txt'), f'- The same question for single classes is settled with yes for all classes from `OrdK` to `OrdG` (25 December, `CodexCrossRootCoverage`, {CX}). Table: end of section 4 of the exposition. Section 7 there names what is left.')]
T['crossroot'] += [
  (PG, 'SS-ROOT row; blocked rows 13, 25 | **yes, holds as stated**, N:integrate-gemini-1; filed; `NamesC` stays open |',
   'SS-ROOT row; blocked rows 13, 25 | **yes, holds as stated**, N:integrate-gemini-1; filed; `NamesC` was open then; it is proved since the evening of 25 December (Codex, N:integrate-evening) |'),
  (PG, 'as stated**, N:integrate-gemini-4; filed. The claim file aims at Γ₀; this is not reached. `NamesC` stays open |',
   'as stated**, N:integrate-gemini-4; filed. The claim file aims at Γ₀; this is not reached. `NamesC` was open then; it is proved since the evening of 25 December (Codex, N:integrate-evening) |'),
  (PG, ' on [φ(ω+1,0), C). **Checked 24 December, N:integrate-gemini-7: holds as stated, filed.** `NamesC` stays open |',
   ' on [φ(ω+1,0), C). **Checked 24 December, N:integrate-gemini-7: holds as stated, filed.** `NamesC` was open then; it is proved since the evening of 25 December (Codex, N:integrate-evening) |')]
T['recover'] = [
  (OT, old('ot7two.txt'), f'**Two words are settled:** any two words, made by application and composition, show the same patterns on two points for all movers, without conditions (`CodexRecoverTwo.two_words`, {CX}); so do all words aᵏ and aᵏ∘b together (`Both.signed_chains`), and some larger families (`Tower.signed`). **Left** are three or more words not of this kind. It is enough to look at one equation class and one missing word among finitely many left powers of the letter (`two_iff_tests_from`). If two movers differ on two points, a least such point is an epsilon number x with t·x = x for some t, 0 < t < x (`first_two`; the first part by Gemini, `GeminiRecoverFirstFailureReflection`, both checked {N})'),
  (OT, old('ot7bands.txt'), 'Left: for n = 7 the points in [γ(3)·γ(0), μ₄); for n = 8 those in [γ(3), μ₃); for n = 9 those in [γ(2), γ(4)); for n ≥ 10 those in [μ, γ(n−2)). '),
  (OT, 'μ₄ is μ formed for the fourth left power of z; γ(1) < μ < γ(2) < σ < γ(3) < μ₄ < γ(4) (Gemini, checked N:integrate-gemini-8) |',
   f'μ₃ and μ₄ are μ formed for the third and the fourth left power of z; γ(1) < μ < γ(2) < σ < γ(3) < μ₄ < μ₃ < γ(4) (Gemini, checked N:integrate-gemini-8, {N}) |'),
  (BL, 'nothing new for n ≥ 7. Open: n ≥ 7 |',
   f'nothing new for n ≥ 7. 25 Dec, evening, checked and filed ({N}): Codex, any two words on two points, and reductions (22 modules `CodexRecover*`); Gemini, further parts of the tables for n = 7, 8, 9. Open: three or more arbitrary words; the tables for n ≥ 7 |'),
  (BL, 'Many more pairs since then (N:integrate-gemini-11, N:integrate-gemini-12); the description of what is left is the same.',
   f'Many more pairs since then (N:integrate-gemini-11, N:integrate-gemini-12). **Two words on two points are settled 25 Dec by Codex** (`CodexRecoverTwo.two_words`, no conditions, checked and filed, {N}); left are three or more words.'),
  (RM, '| Two points and more, from n = 7 on. Blocked rows 12, 24. |', '| Two points and more, for three or more words; as tables, from n = 7 on. Blocked rows 12, 24. |'),
  (RM, 'for one word w (`multi_invariant_towerMonoid`) [Lean, by Gemini, checked N:integrate-gemini-11]; the rest is equivalent',
   f'for one word w (`multi_invariant_towerMonoid`) [Lean, by Gemini, checked N:integrate-gemini-11]; on two points for any two words (`two_words`) [Lean, {CX}]; the rest is equivalent'),
  (RD, 'among them w with every word made from w by application alone (`two_invariant_pair_pureApp`) (N:integrate-gemini-11, sections 1 and 2; N:integrate-gemini-12, section 3).',
   f'among them w with every word made from w by application alone (`two_invariant_pair_pureApp`) (N:integrate-gemini-11, sections 1 and 2; N:integrate-gemini-12, section 3).\n\n**Two words settled, 25 December [Lean, {CX}]:** on two points any two words, made by application and composition, show the same patterns for all movers, without conditions (`CodexRecoverTwo.two_words`). This contains all results on two words above. The same for all words aᵏ, aᵏ∘b together (`Both.signed_chains`) and for some larger families (`Tower.signed`). For any number of words the question on two points is reduced to tests with one class of equal words and one word outside it (`two_iff_tests_from`), and a least point at which two movers differ is an epsilon number that absorbs a smaller positive one (`first_two`; epsilon number: `GeminiRecoverFirstFailureReflection`, by Gemini, same reader). Tables: for n = 7 left are the points in [γ(3)·γ(0), μ₄), for n = 8 those in [γ(3), μ₃), for n = 9 those in [γ(2), γ(4)) (by Gemini, same reader). Open: three or more arbitrary words, and row 12.')]
T['mixed'] = [
  (OT, '**One way narrowed.** A least chart is also excluded',
   f'**All Mixed tapes at once** (25 December, {CX}). If at one of the five places the test fails, no Mixed tape has a least chart, not only the seed; if none fails, the seed has one (`some_mixed_iff`). The whole question is the same as these five tests and one more statement, that a certain drop by one never happens at the rows added later (`mixed_least_iff`). All of this is open.\n\n**One way narrowed.** A least chart is also excluded'),
  (BL, 'none of these decides a place of the seed.', f'none of these decides a place of the seed. Codex, 25 Dec, checked and filed ({N}): the whole question is equivalent to the five tests of the seed and one statement on later rows (`CodexMinimaTransfer.mixed_least_iff`); one failed test excludes a least chart for every Mixed tape.'),
  (BL, 'one chart with one number below G settles the seed in the negative |', f'one chart with one number below G settles the seed in the negative, and with it every Mixed tape (`some_mixed_iff`, Codex, {N}). Codex goes on (claim of 22:00) |')]
T['patterns'] = [
  (OT, 'for n = 4 this is one case, b ≤₂ y, not b ≤₃ y, a ≤₄ y (N:walls3-cover-row, section 4; N:integrate-gemini-10, section 1).',
   f'for n = 4 this is one case, b ≤₂ y, not b ≤₃ y, a ≤₄ y (N:walls3-cover-row, section 4; N:integrate-gemini-10, section 1). Over the least such y there is moreover a pair i < y < j of a certain form in the set, so for sets of at most three points row four is exact (`crossing_row_four_arch`, `row_four_exact_of_card_le_three` [Lean, by Gemini, checked {N}]).'),
  (BL, 'Left: for n = 4 the one case s = 2, for n ≥ 5 the cases 2 ≤ s ≤ k − 2, 4 ≤ k ≤ n.',
   f'Left: for n = 4 the one case s = 2, for n ≥ 5 the cases 2 ≤ s ≤ k − 2, 4 ≤ k ≤ n. Gemini, 25 Dec, evening: such a crossing with s = 2 needs an arch over it (`GeminiWallsFourArch`, checked and filed, {N}); it is not excluded.'),
  (BL, 'the missing step is that B\\* ⊢ P\\* fails (`GeminiPatOrdLSRIncomplete`, filed, N:integrate-gemini-12, section 1).',
   f'the missing step is that B\\* ⊢ P\\* fails (`GeminiPatOrdLSRIncomplete`, filed, N:integrate-gemini-12, section 1). **This step is done** (`GeminiPatOrdLSRRefute.not_CN_LSR`, checked and filed, {N}): for N = 3 the rules are incomplete also with the new rule.'),
  (BL, 'H_N itself is neither proved nor refuted, and is not taken up unless the user says so |',
   f'H_N itself is neither proved nor refuted, and is not taken up by us unless the user says so. Codex works on it since 25 Dec, 21:02, and has not finished (state of 22:00, {N}, section 4): H₃ is proved at some patterns Q, among them those with the values of the four hard pairs; not in general, so there is no bound for κ₃ |'),
  (PO, 'the rules are incomplete also with the new one; N:integrate-gemini-12, section 1.)',
   f'the rules are incomplete also with the new one; N:integrate-gemini-12, section 1. Evening: this is proved, `GeminiPatOrdLSRRefute.BStar_not_derivesLSR_PStar`, so for N = 3 the rules with the new one are incomplete [Lean, by Gemini, statements compared, {N}].)'),
  (RM, 'What is left, completeness with one more rule, belongs to blocked row 35 |', f'With one more rule it is false too, for N = 3 (`GeminiPatOrdLSRRefute.not_CN_LSR`, by Gemini, second reader {N}). Whether other rules suffice belongs to blocked row 35 |')]
T['zfc'] = [
  (WD, '- `CertConverse n` is the most modest converse: does a tape of width n, all of whose width has ranks, have a certificate in some system? Not looked at.',
   f'- `CertConverse n` looked like the most modest converse: does a tape of width n, all of whose width has ranks, have a certificate in some system? **It is not easier** (25 December, evening): for n ≥ 4, `HasCert n` and `HasLong n` are equivalent (`DotWidthFourDisplay.cert_iff_long_plain` [Lean, by Dot, statements checked {N}]), so `CertConverse 4` is the same as `HasLong 4`. It is enough to find certificates for one computable list of tapes (`universal_iff_cert`); at width 4 these tapes have ranks, whether they have certificates is open.'),
  (BL, 'Where to start: A-R1417, sections 2 and 5, then A-R1416', f'Partial result by Codex, 25 Dec, checked and filed ({N}): two arbitrary points above β are copied, and three if the first two are β and β+1 (`CodexFirstRoof*`); for three points anywhere it is stated what a failure must look like (`three_obstruction`). Ranks do not follow. Where to start: A-R1417, sections 2 and 5, then A-R1416')]
T['dot'] = [
  (BL, 'They are not ranks. Missing: row 14,', f'They are not ranks. (Dot, 25 Dec, evening, given up: 17 more modules `DotRankD2Virtual*` with certificates for blocks after this row, checked and filed, {N}; still no rank.) Missing: row 14,'),
  (BL, 'By the same source one wall at each limit of walls is enough; whether it is always there is open |', f'By the same source one wall at each limit of walls is enough; whether it is always there is open. Dot, 25 Dec, evening, given up, checked and filed ({N}): the least ordinal with no wall at or above it is a power of ω and at most S_E (`DotEClosurePrincipalDesert.global_desert_power`); whether it is S_E is open |')]
T['modules'] = [
  (MO, '### 5.12 Groups filed on 25 December (32)', '### 5.12 Groups filed on 25 December (40)'),
  (MO, '`GeminiWallsCrossingGeTwo.crossing_row_ge_two`, `RoadWallsDef.Sg.transfer` *(N:walls3-cover-row, N:integrate-gemini-10)*',
   f'`GeminiWallsCrossingGeTwo.crossing_row_ge_two`, `RoadWallsDef.Sg.transfer` *(N:walls3-cover-row, N:integrate-gemini-10)*. `GeminiWallsFourArch`: such a crossing with s = 2 needs an arch over it. `crossing_row_four_arch` *(row 37, {N})*'),
  (MO, 'and there is a candidate pair; incompleteness is **not** proved, in spite of the name.', f'and there is a candidate pair; that this pair refutes completeness is proved in `GeminiPatOrdLSRRefute` (`not_CN_LSR`, {N}).'),
  (MO, '\n\n### 5.13 Provisional and left out', f"""
- **`CodexCrossRoot*`** (42 modules, by Codex, statements of the end theorems checked by one of ours) CROSS-ROOT: programs for names on all classes up to `OrdG` and on a larger one; what is left of the main question. End module `CodexCrossRootCoverage`. `namesC`, `namesG`, `WeakWords.names_words`, `WeakWords.main_iff_remaining` *(rows 1, 13, 25, {N})*
- **`CodexRecover*`** (22 modules, by Codex, checked in the same way) RECOVER: any two words on two points; families of words; reductions for more words. `Two.two_words`, `Both.signed_chains`, `Rules.two_iff_tests_from` *(rows 12, 24, {N})*
- **`CodexMinima{{Crossing, Nested, Transfer}}`** (3 modules, by Codex, checked in the same way) MIXED-MINIMA: the question for all Mixed tapes as five tests on the seed and one statement on later rows. `CodexMinimaTransfer.mixed_least_iff`, `some_mixed_iff` *(rows 11, 30, {N})*
- **`CodexFirstRoof*`** (13 modules, by Codex, checked in the same way) Copies of points above a first failing roof: two points anywhere, three at the boundary. Nothing on ranks. `copy_two`, `copy_boundary`, `three_obstruction` *(row 36, {N})*
- **`DotWidthFourDisplay*`** (5 modules, by Dot, statements checked by one of ours) Certificates for all tapes of width n exist exactly if long charts do, n ≥ 4. Neither is shown to exist. `cert_iff_long_plain`, `universal_iff_cert` *({N})*
- **`DotRankD2Virtual*, DotEClosurePrincipalDesert*`** (17 and 2 modules, by Dot, checked in the same way) Two attempts that were given up: blocks for D₂, without a rank; the least ordinal above all walls on E is a power of ω. `DotEClosurePrincipalDesert.global_desert_power` *(rows 31, 5, {N})*
- **`GeminiRecover{{BandThreeMulG0Seven, BandThreeUpperEight, R6BandEightComplete, MuBandNine, FirstFailureReflection}}`** (5 modules, by Gemini, checked in the same way) RECOVER: further parts of the tables for n = 7, 8, 9; a least point of failure is an epsilon number. *(rows 12, 24, {N})*

### 5.13 Provisional and left out""")]
LOGTEXT2 = f"""**integrate-evening, part 2** (25 December 2026, state of 22:00, Claude, Opus 5.6) [Lean, by Codex, Dot and Gemini]. *CROSS-ROOT:* `NamesC` and `NamesA` hold, and there are programs for names on all classes up to `OrdG` and on a larger one, without hypotheses; the main question is left for prime tapes outside these classes (42 modules by Codex). *RECOVER:* any two words show the same patterns on two points for all movers; three or more words are open (22 modules by Codex, 5 by Gemini). *MIXED-MINIMA:* the question for all Mixed tapes is the same as five tests on the seed and one statement on later rows; open. *Patterns of order 3:* the rules are incomplete also with the new sixth rule (Gemini); the comparison of patterns stays open, and so does H₃, on which Codex is working, so there is no bound for κ₃. *Order 4:* a crossing needs an arch over it (Gemini); open. *Ranks without a large cardinal:* two points can be copied (Codex); for n ≥ 4 certificates and long charts of width n are the same question (Dot); no rank and no certificate follows. Two attempts by Dot, on D₂ and on closure on E, were given up; their partial results are filed. Note: `lanes/main/agents-2026-12-23/integrate-evening/NOTE.md`."""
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
