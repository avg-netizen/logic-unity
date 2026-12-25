#!/usr/bin/env python3
"""Old and new page texts of compensation-pure.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only. The log paragraph is LOGTEXT; --apply does not write it."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
TX, RD = 'lanes/main/agents-2026-12-23/patterns-text/TEXT.md', 'ROADMAP-DETAILS.md'
SH = 'lean/LogicUnity/CrossRepo/RnWilken2007SkolemHull.lean'
N = 'N:compensation-pure'
T = {}
T['text'] = [
(TX, "For n = 1 this is a theorem.",
     f"For n = 1 this is a theorem; one half of it, that pure order 2 is not longer than order 1 with addition, is also proved in Lean (`RoadPatMatAddOne.lower_one`, {N})."),
(TX, "For n ≥ 3 we have no upper bound.",
     f"For n ≥ 3 we have no upper bound. The converse, κ_{{n+1}} ≤ Core(R_n⁺), is open for n ≥ 2. For n = 2 it holds for the patterns with value at most the wall H [Lean, `RoadPatMatAddTwo.below_H`; {N}]."),
]
T['details'] = [
(RD, "for n = 1 the size was known,",
     f"for n = 1 the size was known, and that this core is at least 1^∞ = κ₂ is now in Lean, `RoadPatMatAddOne.lower_one` ({N});"),
]
# a comment in a module: the header claims a theorem that the file does not contain
T['header'] = [
(SH, "     **`epsilonIntersectionMin = oneInf stdΩ = upsilon 1`**, and the complete classification",
     "     **`epsilonIntersectionMin = oneInf stdΩ = upsilon 1`** (NOT proved in this file; `≥` is\n     `RoadPatMatAddOne.oneInf_le_mu`, `≤` is open here), and the complete classification"),
]
LOGTEXT = f"""**compensation-pure** (25 December 2026, Claude, Opus 5.6; lane C) [Lean, no hypotheses, no second reader yet]. One half of Carlson's compensation conjecture: κ_{{n+1}} ≤ Core(R_n⁺). For n = 1 it is proved (`RoadPatMatAddOne.lower_one`; known in the literature): the core of order 1 with addition is at least 1^∞ (`oneInf_le_mu`), by the older proof for chains in pure order 2, carried over to relations between sums. For n = 2 it is open; proved is the part for patterns of order 3 with value at most the wall H (`RoadPatMatAddTwo.below_H`), a comparison of sizes. For every n ≥ 1: the half follows if the least value with addition over all patterns of pure value ≥ α grows strictly with α (`half_of_descent`), and it is enough to bound the diagonal matrices (`half_of_chains`); but comparing pattern by pattern fails, since a pattern of smaller pure value can have a larger value with addition (`av_not_monotone`). For n ≥ 2 the way used for n = 1 needs an upper bound for κ_{{n+1}} by notations; rows 33 and 35 were not touched. Also found: the header of `RnWilken2007SkolemHull` lists a theorem that the file does not contain. Not proved: the other half for n = 1. Modules `RoadPatMatAddGen`, `Mono`, `Sup`, `One`, `Two`."""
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
