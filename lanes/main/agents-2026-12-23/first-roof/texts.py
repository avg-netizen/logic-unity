#!/usr/bin/env python3
"""Old and new page texts of first-roof (WALLS3).
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:first-roof'
T = {}
OLD = "The converse is left exactly for the walls whose place in the list is an epsilon number from E on (`converse_three_iff` [Lean, no second reader yet])"
NEW = f"The converse is left exactly for the walls whose place in the list is a limit of epsilon numbers above E (`converse_three_iff_limit` [Lean, no second reader yet, {N}])"
T['roadmap'] = [(RM, OLD, NEW)]
T['details'] = [
(RD, OLD, NEW),
(RD, "So `HardWallConverseN 3` holds if and only if the walls whose numbers are epsilon numbers from E on are values (`converse_three_iff` [Lean, no second reader yet]).",
     f"This number is even a limit of epsilon numbers (`least_missing_index_limit_of_epsilons` [Lean, no second reader yet, {N}]). So `HardWallConverseN 3` holds if and only if the walls whose numbers are limits of epsilon numbers above E are values (`converse_three_iff_limit`)."),
(RD, "- *Next statement.* L·ω < H ≤ v, where v is the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_gt`, `first_roof_le_nested` [Lean, no second reader yet]). If no wall lies strictly between L·ω and v, then H = v is a value (`first_roof_eq_nested`), and the next case is the next epsilon number (`next_missing`). Conjecture: H = v = L·ω + L, as for ε₀ in order 2, where the wall is ε₀·ω + ε₀.",
     f"- *The value of H.* H = v = L·ω + L, where v is the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_value` [Lean, no second reader yet, {N}]), as for ε₀ in order 2, where the wall is ε₀·ω + ε₀. So H is a value.\n- *Next statement.* Let i > E be a limit of epsilon numbers and all walls before the wall number i be values. Is this wall a value? The proof for the other epsilon numbers does not carry over: it needs a pattern that lies strictly inside no ≤₂-pair below the supremum of the earlier walls, and at a least counterexample there is none (`nested_below`)."),
(RD, "A proof needs a law for all epsilon numbers at once, not one more step.",
     "The law for epsilon numbers that are not limits of epsilon numbers holds for all orders from 2 on; one for the limits is missing."),
]
T['targets'] = [
(OT, "| H₀, the first wall from L on | **first open case.** L·ω < H₀ ≤ v, where v is the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_gt`, `first_roof_le_nested`, our own). It is enough to show that no hard wall lies strictly between L·ω and v (`first_roof_eq_nested`, our own). Conjecture: H₀ = v = L·ω + L |\n| walls with a larger epsilon number | open. Together with H₀ this is the whole question (`converse_three_iff`, our own) |\n\nA yes for H₀ alone moves the first open case only to the next epsilon number.",
     f"| H₀, the first wall from L on | settled: H₀ = L·ω + L, the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_value`, our own, {N}) |\n| walls whose number is an epsilon number, but no limit of epsilon numbers | cannot be the least counterexample, for any order from 2 on (`least_missing_index_limit_of_epsilons`, our own, {N}) |\n| walls whose number is a limit of epsilon numbers above E | **open; this is the whole question** (`converse_three_iff_limit`, our own, {N}). First case: the supremum of the first ω epsilon numbers after C |\n\nThe first case alone is of little use. Wanted is one law for all limits of epsilon numbers."),
(OT, "**Read first.** N:integrate-dot-2-walls, sections 2 and 3;", f"**Read first.** {N}, sections 3 and 4; N:integrate-dot-2-walls, section 2;"),
]
LOGTEXT = f"""**first-roof** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, no second reader yet]. The first hard wall of order 3 beyond Dot's tower is L·ω + L with L = T·E, and it is the value of the pattern x < a < t < y, x ≤₂ y, a ≤₃ t (`RoadWalls3FirstRoofValue.first_roof_value`). The argument is a law for every order n ≥ 2 (`RoadWalls3EpsLaw`): the index of a least hard wall that is no value is a limit of epsilon numbers. So `HardWallConverseN 3` is left exactly for the walls with such an index above E (`converse_three_iff_limit`). It stays open."""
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
