#!/usr/bin/env python3
"""Old and new page texts of integrate-dot-walls3 (WALLS3).
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
N = 'N:integrate-dot-walls3'
T = {}
OLD = "The converse is left exactly for the walls whose place in the list is a limit of epsilon numbers above E (`converse_three_iff_limit` [Lean, no second reader yet, N:first-roof])"
NEW = f"The converse is left exactly for the walls whose place in the list is above E and in the range of φ_(ω·2), the Veblen function of index ω·2 (`converse_three_iff_phi` [Lean, from Dot's laws, statements compared, {N}])"
T['roadmap'] = [(RM, OLD, NEW)]
T['details'] = [
(RD, OLD, NEW),
(RD, "So `HardWallConverseN 3` holds if and only if the walls whose numbers are limits of epsilon numbers above E are values (`converse_three_iff_limit`).",
     f"Dot's laws go further: for every n ≥ 2 this number is in the range of φ_(ω·2), the Veblen function of index ω·2 (`least_missing_index_phiOmegaDouble_range` [Lean, by Dot, statements compared, {N}]). So `HardWallConverseN 3` holds if and only if the walls whose numbers are above E and in this range are values (`converse_three_iff_phi`)."),
(RD, "- *Next statement.* Let i > E be a limit of epsilon numbers and all walls before the wall number i be values. Is this wall a value? The proof for the other epsilon numbers does not carry over: it needs a pattern that lies strictly inside no ≤₂-pair below the supremum of the earlier walls, and at a least counterexample there is none (`nested_below`).",
     f"- *The laws* [Lean, by Dot, statements compared, {N}]. Let w(i) be the wall number i, L the least point that is ≤₁ w(i), and all earlier walls values. If i is an epsilon number and d < i is its exact depth as a limit of such numbers, then w(i) = L·ω + L + w(d) (`transDepth_roof_exact`). There are such laws for the fixed points of φ_r and of φ_(ω+r), r finite, and for the range of φ_ω, each with a longer first part (`finite_stage_depth_exact`, `common_depth_exact`, `post_stage_depth_exact`), and all these walls are values.\n- *Next statement.* One law for all φ_ζ with ζ < i; a conjecture stands in {N}, section 3. It would move the first open case to the numbers i with φ_i(0) = i. It does not settle the question: the numbers of walls go on at least to κ₃."),
(RD, "The law for epsilon numbers that are not limits of epsilon numbers holds for all orders from 2 on; one for the limits is missing.",
     "The laws hold for all orders from 2 on, up to the range of φ_(ω·2). A proof that does not climb from level to level is missing."),
]
T['targets'] = [
(OT, "| walls whose number is a limit of epsilon numbers above E | **open; this is the whole question** (`converse_three_iff_limit`, our own, N:first-roof). First case: the supremum of the first ω epsilon numbers after C |\n\nThe first case alone is of little use. Wanted is one law for all limits of epsilon numbers.",
     f"| walls whose number is not in the range of φ_(ω·2), the Veblen function of index ω·2 | cannot be the least counterexample, for any order from 2 on; the walls are given by explicit laws (`least_missing_index_phiOmegaDouble_range`, Dot, checked {N}) |\n| walls whose number is above E and in the range of φ_(ω·2) | **open; this is the whole question** (`converse_three_iff_phi`, {N}) |\n\nOne more level is of little use. Wanted is one law for all φ_ζ with ζ < i (conjecture: {N}, section 3), or a proof that does not climb from level to level. Such a law alone does not settle the question ({N}, section 4)."),
(OT, "**Read first.** N:first-roof, sections 3 and 4;", f"**Read first.** {N}, sections 2 to 4; N:first-roof, section 3;"),
]
LOGTEXT = f"""**integrate-dot-walls3** (25 December 2026, Claude, Opus 5.6; component 3) [Lean, by Dot, statements compared]. Dot's 132 modules `DotWalls3EpsilonRoof*` are filed unchanged. For every order n ≥ 2 they compute the hard walls, as long as all earlier ones are values, through all finite levels of the Veblen functions, the level ω and the levels ω + r, with every transfinite depth of limits (`finite_stage_depth_exact`, `common_depth_exact`, `post_stage_depth_exact`). So the number of a least hard wall that is no value is in the range of φ_(ω·2) (`least_missing_index_phiOmegaDouble_range`), and `HardWallConverseN 3` is left exactly for the walls with such a number above E (`RoadWalls3SecondLimit.converse_three_iff_phi`). It stays open; further levels do not end the question."""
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
