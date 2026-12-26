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
