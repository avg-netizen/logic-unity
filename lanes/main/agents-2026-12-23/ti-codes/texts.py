#!/usr/bin/env python3
"""New texts for the pages (ti-codes, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --show: prints old and new. texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
EX, RM = 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('2b', RM, "along each fixed notation below φ(1,0,0,0) added: `nd_ut_prv` [Lean, no second reader yet], N:ti-sentence)",
 "along each fixed notation below φ(1,0,0,0) added: `nd_ut_prv` [Lean, no second reader yet], N:ti-sentence; and with transfinite induction up to each fixed sum of the comparator, in which the canonical codes embed with their order: `nd_tc_prv`, `Ras.Hil.nd_uc_prv` [Lean, no second reader yet], N:ti-codes)"),
('row2', RM, "(`tix_nd`, `tix_each`) [Lean, no second reader yet; N:godel-ti] |",
 "(`tix_nd`, `tix_each`) [Lean, no second reader yet; N:godel-ti]. **The same for the full order of the canonical codes**: no descent of the codes excludes a contradiction in the coded system with transfinite induction up to each fixed sum of the comparator (`nd_tc_prv`); finitely many clauses determine the order there (`sat_iff_lt`). ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code derives that no sequence of codes below a fixed code descends, for each fixed code, and does not derive that no sequence of canonical codes descends (`tdx_all`) [Lean, no second reader yet; N:ti-codes]. Not shown: the passage from the sums to the code strings inside the coded system, for all its formulas and codes at once |"),
('expo', EX, "[Modules `RoadWeakBaseUnpTi*.lean`; no second reader yet.]",
 "[Modules `RoadWeakBaseUnpTi*.lean`; no second reader yet.]\n\n**Nor does induction along each fixed code.** Now take ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code, with no bound φ(1,0,0,0). For each fixed canonical code this system derives that no sequence of codes below it descends. It does not derive that no sequence of canonical codes descends, nor Kruskal's theorem for the terms over c, g, f [`Ras.Unp.tdx_all`]. So each initial piece of the order is derivable, and the whole is not. The coded system behind this has transfinite induction up to each fixed sum of the comparator; the canonical codes embed in these sums, with their order [`Ras.cx_lt`]. RCA₀ derives: if no sequence of canonical codes descends, then this coded system has no contradiction, also in its usual form with axiom schemes [`Ras.nd_tc_prv`, `Ras.Hil.nd_uc_prv`]. The order enters by finitely many clauses. A function of a model of RCA₀ that satisfies them has the value 1 exactly for \"x and y are sums and x is before y\" [`Ras.sat_iff_lt`]. Not shown: the passage from the sums to the code strings inside the coded system for all its formulas and codes at once; for each fixed code and formula it is derivable there [`Ras.Unp.dv_code_ti`]. [Modules `RoadWeakBaseRas*.lean`, `RoadWeakBaseUnpTc*.lean`; no second reader yet; N:ti-codes.]"),
('indep', EX, "it derives neither this nor the finite forms [`Ram.Unp.tix_nd`, `Ram.Tib.tix_finite`; no second reader yet].",
 "it derives neither this nor the finite forms [`Ram.Unp.tix_nd`, `Ram.Tib.tix_finite`; no second reader yet]; and a second one, with transfinite induction along each fixed canonical code, which does not derive this either [`Ras.Unp.tdx_all`; no second reader yet]."),
]
I[3] = (I[3][0], EX, "only one further system is treated in Lean, with transfinite induction along each fixed notation below φ(1,0,0,0); " + I[3][2], "two further systems are treated in Lean. One has transfinite induction along each fixed notation below φ(1,0,0,0); " + I[3][3].replace("; and a second one, with transfinite", ". The other has transfinite").replace("canonical code, which does not derive this either", "canonical code; it does not derive that no sequence of canonical tapes descends"))
fl = ('--apply', '--show'); keys = [a for a in sys.argv[1:] if a not in fl]; bad = 0; P = {}
for k, f, o, n in I:
    if keys and k not in keys: continue
    s = P.get(f) or (R / f).read_text(); c = s.count(o)
    print('ok ' if c == 1 else 'BAD', k, f, c); bad += c != 1
    if '--show' in sys.argv: print('OLD:', o, '\nNEW:', n, '\n')
    P[f] = s.replace(o, n) if c == 1 else s
if '--apply' in sys.argv and not bad:
    for f, s in P.items(): (R / f).write_text(s)
sys.exit(bad > 0)
