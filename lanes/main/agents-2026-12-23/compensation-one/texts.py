#!/usr/bin/env python3
"""Old and new page texts of compensation-one.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
RD = 'ROADMAP-DETAILS.md'
N = 'N:compensation-one'
T = {}
T['details'] = [
(RD, "for n = 1 the size was known, and that this core is at least 1^∞ = κ₂ is now in Lean, `RoadPatMatAddOne.lower_one` (N:compensation-pure);",
     f"for n = 1 the core is exactly the set of the ordinals below 1^∞ = κ₂, so the compensation conjecture holds for n = 1 (`RoadCompensOne.compensation_one`, `core_one` [Lean, no hypotheses], {N}, with the lower bound from N:compensation-pure; the size was known from Wilken 2007);"),
]
LOGTEXT = """**compensation-one** (25 December 2026, Claude, Opus 5.6; lane A) [Lean, no hypotheses; `RoadCompensOneSums`, `…Min`, `…Theta`, `…World`, `…Value`, `…Cover`, `RoadCompensOne`]. The least ordinal that is ≤₁ all greater ones in R₁⁺, order one with addition, is 1^∞ (`mu_eq`), and so the core of R₁⁺ and the core of pure order 2 have the same order type (`compensation_one`): Carlson's compensation conjecture for n = 1, without citation. Lane C had proved the lower bound. The result is known (Wilken 2007, Corollary 5.10); the proof is another one. Each principal ordinal x gets a value in Wilken's functions from the value of its reach, computed one level higher, and from the greatest earlier value with a reach at least as great. That this map keeps the order is shown with finite sets that have no smaller covering; for one row such sets contain the end of the reach of each of their principal points (`Mn.reach`). Not proved: Wilken's formula for the reaches, and anything for n ≥ 2."""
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
