#!/usr/bin/env python3
"""Old and new page texts of integrate-dot-2, part 2 (WITNESSES (F), RANK). Same use as integrate-dot-1/texts.py.
texts.py [keys]          : checks for every item that each old text occurs exactly once (nothing written)
texts.py --show [keys]   : prints old and new
texts.py --apply [keys]  : writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
OT, RM, RD = 'lanes/main/OPEN-TARGETS.md', 'ROADMAP.md', 'ROADMAP-DETAILS.md'
PG, BL = 'lanes/main/PROVISIONAL-GEMINI.md', 'lanes/main/BLOCKED-OPUS56.md'
N = 'N:integrate-dot-2'
T = {}
T['witnesses'] = [
(OT, "| tapes outside the two families | everything open |",
     f"| tapes outside the two families | everything open. For every tape (F) is the same as a question on finite tables: is the reply of the smallest number that solves the row minimal among the replies of all numbers that solve it (`universal_iff_numeric`, Dot, checked {N})? This restates (F) and settles no case |"),
(OT, "Dot's proof needs a second source for the triple before; for d = 8 there is none (`second_source_iff`) |\n",
     "Dot's proof needs a second source for the triple before; for d = 8 there is none (`second_source_iff`) |\n"
     f"| raised, d = 8, n ≤ 64 | (F) holds (`eight_every_through_sixtyfour`, Dot, checked {N}). The proof does not decide whether the triple exists. It works for d = 4m, n ≤ 8d, m ≥ 2 a power of two, if at q = 0 the triple exists for (m, 4m). For m = 2 it does; for m = 4 it does not, so d = 16 is not reached; for m = 8 (d = 32) this is open |\n"),
(OT, "| raised, d ≥ 8, n = 4d, the triple exists | **first open case of this family, with d = 4 and n = 32**: the comparison at one height",
     "| raised, d ≥ 16, n = 4d, the triple exists | open; the **first open cases of this family** are d = 4, n = 32; d = 8, n = 65; d = 16, n = 64. The comparison at one height"),
(OT, "| raised, d ≥ 8, 4d < n < 8d, the triple exists |", "| raised, d ≥ 16, 4d < n < 8d, the triple exists |"),
(OT, "| raised, n ≥ 8d | the comparison", "| raised, n ≥ 8d (for d = 8: n > 64) | the comparison"),
(BL, f"n = 16 also by Dot with another proof (`DotWitnessRaisedBandFork`, N:integrate-dot-1); (F) open |",
     f"n = 16 also by Dot with another proof (`DotWitnessRaisedBandFork`, N:integrate-dot-1). Second new case, by Dot: d = 8, n ≤ 64 (`DotWitnessForkRecordBoundaryEvery`, checked and filed, {N}); (F) open |"),
(BL, "so (F) holds there. Open: d ≥ 8 |",
     f"so (F) holds there. For d = 8 and n ≤ 64 (F) holds whether or not the triple exists (`eight_every_through_sixtyfour`, Dot, checked and filed, {N}). Open: the triple itself for d ≥ 8; (F) for d = 4, n ≥ 32, for d = 8, n > 64, and for d ≥ 16, n ≥ 4d |"),
(RM, "(`every_d4_lt_32`, by Gemini, second reader N:integrate-gemini-7); the first open cases are d = 4, n = 32 and d = 8 with n = 4d (OPEN-TARGETS, section 2).",
     f"(`every_d4_lt_32`, by Gemini, second reader N:integrate-gemini-7) and for d = 8 and n ≤ 64 (`eight_every_through_sixtyfour`, by Dot, {N}); the first open cases are d = 4, n = 32; d = 8, n = 65; d = 16, n = 64 (OPEN-TARGETS, section 2)."),
(RD, "k ≥ 3 is open. No counterexample.",
     f"k ≥ 3 is open. 25 December: under total F every tape of the raised family with d = 8 and n ≤ 64 passes, whether or not the triple exists (`eight_every_through_sixtyfour` [Lean, by Dot, statements compared {N}]). And (F) for all tapes is equivalent to a minimality statement on finite tables (`universal_iff_numeric` [Lean, by Dot, same note]), which settles no case. No counterexample."),
]
T['rank'] = [
(OT, "moved copies of the row (14,…,21) has one (`D2_rank_iff_stripes`, Dot, checked N:integrate-dot-1) |",
     f"moved copies of the row (14,…,21) has one (`D2_rank_iff_stripes`, Dot, checked N:integrate-dot-1). For the rows from 15 or 16 on, with all copies, the inductive certificates that such a proof uses are there for every m (`D2_stripes_red`, `D2_stripes_rich`, Dot, checked {N}); for rows 9 to 13 also (`D2_first_close_red`). Row 14 and the step to the whole tape are open |"),
(BL, "What is missing by Dot's closing memo of 23:02: a frame for the last row of this family, which reads a pair and an older alias at once.",
     f"The frame for the last row, missing on 24 December, is there now, **by Dot, checked and filed ({N})**: certificates (`Red`, `AnchorRich`) for the rows from 15 or 16 on with every number of copies (`D2_stripes_red`, `D2_stripes_rich`), and for rows 9 to 13 (`D2_first_close_red`, `D2_first_close_rich`). They are not ranks. Missing: row 14, which after three calls becomes a stage over the header (10,11,12) (`D2_fourth_route`), for which there is no certificate; one common site for the two certificates, which now stand over different ones (`deck10`, `deck10Plus`); the step to the whole tape."),
(RD, "(`D2_rank_iff_stripes`) [Lean, by Dot, second reader N:integrate-dot-1]; open.",
     f"(`D2_rank_iff_stripes`) [Lean, by Dot, second reader N:integrate-dot-1]. 25 December: certificates for the rows from 15 on with every number of copies and for rows 9 to 13 (`D2_stripes_red`, `D2_first_close_red`) [Lean, by Dot, statements compared {N}]; row 14 and the rank itself are open."),
]
T['provisional'] = [
(PG, "3 on the raised family of (F). The Gemini modules that they use were checked before.",
     f"3 on the raised family of (F). **Of 25 December** ({N}): 14 more on the raised family, 10 on (F) for arbitrary rows, 38 on the tape D₂ of blocked row 31. The Gemini modules that they use were checked before."),
]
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
