#!/usr/bin/env python3
"""Old and new texts of the note additive-text. Same use as novelty/texts.py.
texts.py [keys]          : checks that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
B = 'lanes/main/agents-2026-12-23/'
RM, RD = 'ROADMAP.md', 'ROADMAP-DETAILS.md'
C = "it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty))"
CN = C[:-1] + "; the bound holds for every reading of \"core\" (`type_std_le_of_core_below` [Lean], N:additive-text))"
T = {
'core': [(RM, C, CN), (RD, C, CN)],
'kreisel': [
(RD, "(4) `pto (N−1)` is the usual ordinal: Kreisel's theorem, from the literature.",
 "(4) The usual ordinal is at most `pto (N−1)`, since `pto` admits more orders; Kreisel's theorem is needed only for equality (N:additive-text, section 3)."),
(B+'patterns-text/TEXT.md', "| 4 | p_{N−1} is the usual ordinal | Kreisel's theorem that true Σ¹₁ sentences do not change the ordinal; from the literature |",
 "| 4 | p_{N−1} is at least the usual ordinal | immediate: step 3 admits more orders. That they are equal is Kreisel's theorem that true Σ¹₁ sentences do not change the ordinal; from the literature |"),
(B+'patterns-text/TEXT.md', "Step 4 is needed because the definition in step 3 asks the theory to prove only the minimum principle, not that the order is linear.",
 "Step 4 is there because the definition in step 3 asks the theory to prove only the minimum principle, not that the order is linear."),
],
}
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
