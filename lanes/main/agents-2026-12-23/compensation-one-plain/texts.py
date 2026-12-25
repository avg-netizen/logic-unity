#!/usr/bin/env python3
"""Old and new page texts of compensation-one-plain.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
N = 'N:compensation-one-plain'
RD, FR = 'ROADMAP-DETAILS.md', 'I1-FRONTIER.md'
T = {}
T['details'] = [
(RD, "(`RoadCompensOne.compensation_one`, `core_one` [Lean, no hypotheses], N:compensation-one, with the lower bound from N:compensation-pure;",
     f"(`RoadCompensOne.compensation_one`, `core_one` [Lean, no hypotheses], N:compensation-one, with the lower bound from N:compensation-pure; stated from plain definitions in `RoadCompensOnePlain`, {N};"),
]
T['frontier'] = [
(FR, "Wilken 2007 assignment (partly conditional, see note)",
     f"Wilken 2007 assignment (the conditional part is void: its hypothesis `Wilken2007SkolemBridge` has no instance; Corollary 5.1 is proved without it, `RoadCompensOneBridge.inCore_iff`, {N})"),
]
LOGTEXT = """**compensation-one-plain** (25 December 2026, Claude, Opus 5.6; lane A) [Lean, no hypotheses; `RoadCompensOnePlain`, `RoadCompensOnePlainProof`, `RoadCompensOneBridge`]. The compensation conjecture for n = 1 is stated from plain definitions: the core of R₁⁺ is the set of the ordinals below 1^∞, 1^∞ is the least ordinal ≤₁ all later ones there, and the core of R₁⁺, the core of pure R₂ and the matrices with at most two rows have the same order type; five statements, one theorem `CompensOne.compensOne`. A correction: the record `Wilken2007SkolemBridge` in `RnWilken2007Assignment` has no instance (`bridge_empty`), since it asks for a least covering of every `RelPattern` and some have no covering at all; so `thm_3_2_of_bridge` and `cor_5_1_of_bridge` said nothing. Corollary 5.1 is now proved without the record (`inCore_iff`); Theorem 3.2 is not. Three module headers now point to `RoadCompensOne`."""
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
