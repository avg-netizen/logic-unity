#!/usr/bin/env python3
"""Old and new texts of the note novelty. Same use as integrate-dot-2/texts.py.
texts.py [keys]          : checks that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
B = 'lanes/main/agents-2026-12-23/'
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ADD = "is at least as long as the standard matrices with n+1 rows (`PatMat.Add.type_std_le_core` [Lean], N:additive-lean)."
NEW = ADD[:-1] + "; for n = 1 the size was known, for n ≥ 2 the bound was not found in the literature, and it conflicts, by reading, with a claim of Wilken on n = 2 (N:novelty))."
NEW = NEW.replace("N:additive-lean);", "N:additive-lean;")
T = {
'credit': [
(B+'zfc-lower/NOTE.md', "Proposition 2 is a change of it made here |",
 "Proposition 2 is a change of it made here. The idea to put successor and limit rows on such a ribbon, so that the index depends on m, is earlier: hzyhhzy, `lift-participating-bms-spare` (15 October 2026), in an auxiliary calculus with other rows, without a statement on ranks; found only afterwards (N:novelty) |"),
(OT, "One single tape with a rank at least that large: not decided (N:zfc-one-tape)",
 "In the literature (N:novelty): the first encoding and the idea of the second are hzyhhzy's; the size of the ranks and the unprovability for tapes were not found, but the weaker form for Z₂ alone follows with moderate work from two of his texts. One single tape with a rank at least that large: not decided (N:zfc-one-tape)"),
],
'additive': [(RM, ADD, NEW), (RD, ADD, NEW)],
'z3': [
(B+'outside-z2/NOTE.md', "| none | not established: a paper only, which says so itself |",
 "| none | not established by this project: a paper only, which says so itself. Later found: zball-bz/IBLP-PTO-Lean, commit `22a16f5`, says that it has this in Lean (`lean/ZThree/Equality.lean`); not built by us (N:novelty) |"),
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
