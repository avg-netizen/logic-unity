#!/usr/bin/env python3
"""Old and new page texts of strength-three.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
TX, RD = 'lanes/main/agents-2026-12-23/patterns-text/TEXT.md', 'ROADMAP-DETAILS.md'
WL = 'lanes/main/agents-2026-12-23/novelty/WALLS3-LITERATURE.md'
N = 'N:strength-three'
T = {}
T['details'] = [
(RD, "For N ≥ 3 no upper bound is known. For N = 1 and 2 four sound rules",
     "For N ≥ 3 no upper bound is known. For every N, κ_N is the type of the standard matrices with N rows if and only if, for each k, "
     f"the number of the value of (0…0)(1…1)…(k…k) is less than that type (`RoadStrength.answer_eq_iff` [Lean, {N}]); for N = 3 the case k = 1 is "
     "κ₂ + 1 (`num_seed`), the cases k ≥ 2 are open. For N = 1 and 2 four sound rules"),
]
T['text'] = [
(TX, "| Patterns missed by the matrices, N = 2, 3 | `gap_two`, `gap_three` | Lean |",
     "| Patterns missed by the matrices, N = 2, 3 | `gap_two`, `gap_three` | Lean |\n"
     "| Every pattern is the pattern of a matrix, standard or not | `RoadStrength.exists_matrix` | Lean |\n"
     "| Type for N rows = κ_N, iff the numbers of the chain values are less than that type | `RoadStrength.answer_eq_iff` | Lean |\n"
     "| Three rows: the least label is an exact copy, and its last value follows the order of the standard matrices | `RoadStrength.exact_label`, `label_order` | Lean |\n"
     "| No standard matrix with three rows has a value number ε₀·ω, …, ε_ω | `RoadStrength.gap_numbers` | Lean |"),
]
T['literature'] = [
(WL, "(`RoadWalls3Patterns.min_exact`, `pattern_occurs`). Missing: uniqueness.",
     "(`RoadWalls3Patterns.min_exact`, `pattern_occurs`). Uniqueness is proved since (`RoadWalls3Unique.pattern_least`), and with it the rest of "
     f"his argument for three rows (`RoadStrength.exact_label`, `label_order` [Lean, {N}]). It gives that the matrices are not longer than the patterns, not equality."),
]
LOGTEXT = f"""**strength-three** (25 December 2026, Claude, Opus 5.6; lane C) [Lean, no hypotheses, no second reader yet]. Is κ₃ the type τ₃ of the standard matrices with three rows? Open; no upper bound found. koteitan's programme (`bms-elem-pattern`, commit 201f695) is now complete for three rows, since `pattern_least` is its step 3: every matrix has a least label, an exact copy of its pattern, and on standard matrices its last value follows their order (`RoadStrength.exact_label`, `label_order`). This gives only κ₃ ≥ τ₃, which we had, so `gap_two` and `gap_three` do not conflict with it. New criterion, for every N: κ_N = τ_N iff for each k the number of the value of (0…0)…(k…k) is less than τ_N (`answer_eq_iff`). For N = 3 and k = 1 the number is κ₂ + 1 (`num_seed`); k ≥ 2 is open and seems to need row 33 or 35, so it was not tried. Every pattern of order N is the pattern of a matrix with N rows, standard or not (`exists_matrix`). One gap is measured: the last value of (0,0,0)(1,1,0)(1,0,0) has number ε_ω, and no standard matrix has a value number ε₀·ω, …, ε_ω (`RoadStrengthGap.val_gA`, `gap_numbers`). [{N}]"""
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
