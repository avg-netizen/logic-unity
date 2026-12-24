#!/usr/bin/env python3
"""Old and new page texts of finite-unprovable.
texts.py          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --apply  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
ST, EX = 'lanes/main/cross-root/STATE.md', 'lanes/main/cross-root/EXPOSITION.md'
PG, BL, S3 = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md', 'lanes/main/stage-3/EXPOSITION.md'
T = {}
DONE = []  # entered by the main thread
T['5'] = [
(RM, "and for Peano arithmetic with one constant and one symbol with three places (`ftc_pa_prv`) |",
     "and for Peano arithmetic with one constant and one symbol with three places (`ftc_pa_prv`), an implication that Peano arithmetic derives itself (`ftc_pa_pax`, no second reader; N:finite-unprovable). Open: that these systems do not derive the finite form; conditions D1, D3 and the fixed point of Gödel's second theorem are missing |"),
('lanes/main/weak-base/EXPOSITION.md', "for the usual Peano arithmetic the terms over c and f are enough [`Ftm.ftc_pa_prv`].",
     "for the usual Peano arithmetic the terms over c and f are enough [`Ftm.ftc_pa_prv`]. This last implication has no variables for sets, and Peano arithmetic derives it, too [`Unprov.ftc_pa_pax`], because whatever RCA₀ derives without variables for sets is derivable there [`Unprov.cons_rca`]. That Peano arithmetic does not derive the finite statement is not proved here: Gödel's second theorem for it is not in the library."),
]
if __name__ == '__main__':
    a = sys.argv[1:]; ap = '--apply' in a; ks = [x for x in a if x != '--apply'] or [k for k in T if k not in DONE]
    S, bad = {}, 0
    for k in ks:
        for f, o, n in T[k]:
            s = S.setdefault(f, (R/f).read_text()); c = s.count(o)
            if c != 1: bad += 1; print('BAD', k, f, c, repr(o[:90]))
            else: S[f] = s.replace(o, n)
    print('texts', sum(len(T[k]) for k in ks), 'bad', bad)
    if ap and not bad:
        for f, s in S.items(): (R/f).write_text(s)
        print('written', *S)
