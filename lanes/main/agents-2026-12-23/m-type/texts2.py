#!/usr/bin/env python3
"""New texts for the pages (m-type, 24 December 2026). texts.py: checks that each old text occurs exactly once, writes nothing.
texts.py --show: prints old and new. texts.py --apply [KEY...]: writes the pages. For the main thread only."""
import sys, pathlib
R = pathlib.Path(__file__).resolve().parents[4]
KT, EX, RM = 'lanes/main/agents-2026-12-23/kruskal-text/TEXT.md', 'lanes/main/weak-base/EXPOSITION.md', 'ROADMAP.md'
I = [
('older2', KT, "is defined in such a module (`Lanes.AstraA6.FiniteVeblenCoordinates`).",
 "is defined in such a module (`Lanes.AstraA6.FiniteVeblenCoordinates`). It is the only function with the usual clauses: φ(0,…,0,x) = ω^x, and for a > 0, x ↦ φ(P,a,0,…,0,x) enumerates the common fixed points of y ↦ φ(P,b,y,0,…,0) for b < a [Lean: `Std.Mt.phi_V`, `Std.Mt.phi_unique`; no second session has read this; that these are the clauses of the literature: memory]."),
('build2', KT, "LogicUnity.CrossRepo.RoadWeakBaseMTypeRank LogicUnity", "LogicUnity.CrossRepo.RoadWeakBaseMTypePhi LogicUnity"),
]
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
