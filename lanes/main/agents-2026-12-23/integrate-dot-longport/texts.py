#!/usr/bin/env python3
"""Old and new page texts of integrate-dot-longport.
texts.py [keys]          : checks that every old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new texts
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, BL, MO = 'lanes/main/OPEN-TARGETS.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/cross-root/MODULES.md'
ONE, TOT = 'lanes/main/agents-2026-12-23/zfc-one-tape/NOTE.md', 'lanes/main/agents-2026-12-23/zfc-total-f/NOTE.md'
N = 'N:integrate-dot-longport'
T = {}
T['row39'] = [
  (BL, '`zfc-total-f/NOTE.md`, section 4 (statement (d) is false) |',
   f'`zfc-total-f/NOTE.md`, section 4 (statement (d) is false). Dot, 25 Dec, checked and filed ({N}): for starting tapes with a condition on their rows ("right-clean", kept by all calls) there is only one last point of U for each V₀ among the rows longer than the start (`DotLongPortPayoff.grown_ports_unique`); F, D and p_BO satisfy it, the tape G of `zfc-one-tape` and the tapes R_K, K ≤ 4, do not. Open for all other starts; nothing on ranks |'),
  (OT, 'a weaker one, a bound for the number of tops at one bottom, is open (N:zfc-total-f, section 4).',
   f'a weaker one, a bound for the number of tops at one bottom, is open (N:zfc-total-f, section 4), except for starting tapes that satisfy a condition on their rows, where there is only one top (`DotLongPortPayoff.grown_ports_unique` [Lean, by Dot, statements checked {N}]); the tapes F, D and p_BO satisfy it, the tapes R_K for K ≤ 4 do not [computation].'),
  (ONE, 'The conclusion above would also follow if the number of these points at one V₀ is bounded for each starting tape; that is open.',
   f'The conclusion above would also follow if the number of these points at one V₀ is bounded for each starting tape; that is open.\n\n**Added 25 December, evening ({N}):** (d) holds for all right-clean starting tapes [Lean, by Dot: `DotLongPortPayoff.grown_ports_unique`]. F, D and p_BO are right-clean, G is not [computation].'),
  (TOT, '\n\n## 5. Weak points',
   f'\n\n**Added 25 December, evening ({N}):** for right-clean starting tapes there is only one top at each bottom among the rows longer than the start [Lean, by Dot: `DotLongPortPayoff.grown_ports_unique`]. The starting tape above is not right-clean: its row 5 has 2 < 3, and Pa(3) = 1. For such tapes the bound stays open.\n\n## 5. Weak points')]
T['modules'] = [
  (MO, '### 5.12 Groups filed on 25 December (31)', '### 5.12 Groups filed on 25 December (32)'),
  (MO, '- **`DotWalls3EpsilonRoof*`** (132 modules, by Dot,', '- **`DotWalls3EpsilonRoof*`** (143 modules, by Dot,'),
  (MO, 'if all earlier walls are values. *(N:integrate-dot-walls3)*',
   f'if all earlier walls are values; for the next level a lower bound (`DotWalls3EpsilonRoofSecondDepth.second_depth_lower`). *(N:integrate-dot-walls3, {N})*'),
  (MO, '\n\n### 5.13 Provisional and left out',
   f'\n- **`DotLongPort*`** (10 modules, by Dot, statements checked by one of ours) Calls from a right-clean starting tape: among the long rows longer than those of the start, the first point of V determines the last point of U. Without the condition this is false. Nothing on ranks. `DotLongPortInvariant.rightClean_reaches`, `DotLongPortPayoff.grown_ports_unique` *(row 39, {N})*\n\n### 5.13 Provisional and left out')]
LOGTEXT = f"""**integrate-dot-longport** (25 December 2026, Claude, Opus 5.6) [Lean, by Dot]. Ten modules `DotLongPort*` for row 39 checked against two memos, built and filed: from a right-clean starting tape, the long rows that are longer than those of the start have, for each V₀, only one last point of U (`grown_ports_unique`). This is statement (d) of zfc-one-tape under a condition on the start; without it (d) is false, and a bound for the number of these points is open. F, D and p_BO satisfy the condition, G and the tapes R_K for K ≤ 4 do not [computation]. Nothing on ranks, so row 39 stays open. Also filed: the last eleven modules `DotWalls3EpsilonRoof*`, a lower bound for the next level; WALLS3 was settled before by `RoadWalls3CoverExact.walls3`."""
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
